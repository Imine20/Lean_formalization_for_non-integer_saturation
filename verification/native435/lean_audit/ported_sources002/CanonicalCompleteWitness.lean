import Native435ScopeContract
import Lean
import RawOLeanReconciliation
import RawOLeanClosure
import ProjectionReferenceV2
open Lean
namespace CanonicalCompleteWitness

structure Result where
  original : Environment
  scannedParts : Nat
  scannedBytes : Nat
  peakModuleBytes : Nat
  reachable : NameSet
  witnesses : NameSet
  modules : Nat
  completeRecordsScanned : Nat
  completeReachableOccurrences : Nat
  identicalCompleteDuplicates : Nat
  exportedHeaders : Nat
  lowerCompleteCopies : Nat

def qualifiedPart (path : System.FilePath) (value : Json) : IO Unit := do
  let roots ← IO.ofExcept (value.getObjValAs? (Array String) "allowed_roots")
  unless !roots.isEmpty do throw <| IO.userError "No qualified physical roots"
  let actual ← IO.FS.realPath path
  unless roots.any (fun root => actual.toString.startsWith (root ++ "/")) do
    throw <| IO.userError "Complete part escaped qualified frozen roots"

def allowedAxioms : Array Name := #[`propext,`Classical.choice,`Quot.sound]

def reachableNames (env : Environment) (roots : Std.HashMap Name ConstantInfo) : IO NameSet := do
  let result ← IndependentProjectionReferenceV2.closure env roots true
  return result.names

/-- Always pass the complete available PREFIX to the official multipart reader.
A missing intermediate server part is rejected before deserialization. -/
def objectParts (moduleName : Name) : IO (Array System.FilePath) := do
  let base ← IO.FS.realPath (← findOLean moduleName)
  let server := OLeanLevel.server.adjustFileName base
  let privatePart := OLeanLevel.private.adjustFileName base
  let hs ← server.pathExists
  let hp ← privatePart.pathExists
  if hp && !hs then throw <| IO.userError s!"Private object lacks preceding server part: {moduleName}"
  let mut paths := #[base]
  if hs then paths := paths.push (← IO.FS.realPath server)
  if hp then paths := paths.push (← IO.FS.realPath privatePart)
  return paths

structure ModuleScan where
  witnesses : NameSet
  records : Nat
  occurrences : Nat
  duplicates : Nat
  headers : Nat
  lower : Nat
  parts : Nat
  bytes : Nat

private def scanModule (env : Environment) (reachable prior : NameSet)
    (moduleName : Name) (paths : Array System.FilePath)
    (parts : Array (ModuleData × CompactedRegion)) : IO ModuleScan := do
  let kernel := env.toKernelEnv
  let mut witnesses := prior
  let mut completeOccurrences := 0
  let mut duplicateOccurrences := 0
  let mut exportedHeaders := 0
  let mut lowerCopies := 0
  unless parts.size == paths.size do throw <| IO.userError "Multipart reader returned unexpected part count"
  let some (base,_) := parts[0]? | throw <| IO.userError "Empty serialized imported module"
  if base.isModule then
    unless parts.size == 3 do throw <| IO.userError s!"No COMPLETE private tier for module-format object: {moduleName}"
  else
    unless parts.size == 1 do throw <| IO.userError s!"Legacy object has unexpected additional tiers: {moduleName}"
  let some (complete,_) := parts.back? | throw <| IO.userError "No complete imported constant table"
  unless complete.constNames.size == complete.constants.size do
    throw <| IO.userError s!"Complete raw names/table length disagreement: {moduleName}"
  let mut full : Std.HashMap Name ConstantInfo := {}
  for (name,ci) in complete.constNames.zip complete.constants do
    unless name == ci.name do throw <| IO.userError s!"Complete raw key/full-name disagreement: {moduleName}: {name}"
    if full.contains name then throw <| IO.userError s!"Duplicate key within complete imported module: {moduleName}: {name}"
    full := full.insert name ci
  let completeRecordsScanned := full.size
  let mut localMatches := 0
  for (name,ci) in full.toList do
    if !reachable.contains name then continue
    let some actual := kernel.find? name | throw <| IO.userError s!"Complete reachable raw key not in effective kernel: {name}"
    unless IndependentRawOLean.sameConstantInfo ci actual do
      IO.println s!"IMPORTED_RAW_MISMATCH_TYPE_LITERAL_EQUAL {Expr.equal ci.type actual.type}"
      match ci.value? true,actual.value? true with
      | some a,some b => IO.println s!"IMPORTED_RAW_MISMATCH_VALUE_LITERAL_EQUAL {Expr.equal a b}"
      | _,_ => pure ()
      throw <| IO.userError s!"Complete imported occurrence differs from effective whole literal CI: {moduleName}: {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Complete reachable raw unsafe/partial: {name}"
    if ci.isAxiom && !allowedAxioms.contains name then
      throw <| IO.userError s!"Complete reachable raw nonstandard axiom: {name}"
    if witnesses.contains name then duplicateOccurrences := duplicateOccurrences+1
    witnesses := witnesses.insert actual.name
    completeOccurrences := completeOccurrences+1
    localMatches := localMatches+1
  for partIndex in [:parts.size-1] do
    let some (data,_) := parts[partIndex]? | throw <| IO.userError "Lower serialization part index unavailable"
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"Lower part raw names/table length disagreement: {moduleName}"
    let mut localNames : NameSet := {}
    for (name,ci) in data.constNames.zip data.constants do
      unless name == ci.name do throw <| IO.userError s!"Lower raw key/full-name disagreement: {moduleName}: {name}"
      if localNames.contains name then throw <| IO.userError "Duplicate key within lower serialization part"
      localNames := localNames.insert name
      if !reachable.contains name then continue
      let some completeCI := full[name]? |
        throw <| IO.userError s!"Reachable exported header lacks actual sibling complete record: {moduleName}: {name}"
      if ci.isAxiom && !completeCI.isAxiom then
        unless base.isModule && IndependentRawOLean.sameBase ci.toConstantVal completeCI.toConstantVal &&
            ci.isUnsafe == completeCI.isUnsafe do
          throw <| IO.userError s!"Export-only axiom header differs from actual sibling proof: {moduleName}: {name}"
        exportedHeaders := exportedHeaders+1
      else
        unless IndependentRawOLean.sameConstantInfo ci completeCI do
          throw <| IO.userError s!"Reachable nonheader lower occurrence differs from complete literal CI: {moduleName}: {name}"
        lowerCopies := lowerCopies+1
  for path in paths do IO.println s!"IMPORTED_RAW_PART {moduleName} {path}"
  IO.println s!"IMPORTED_RAW_MODULE {moduleName} PARTS {parts.size} COMPLETE {full.size} REACHABLE {localMatches}"
  let bytes := parts.foldl (fun n p => n + p.2.size.toNat) 0
  return {
    witnesses := witnesses
    records := completeRecordsScanned
    occurrences := completeOccurrences
    duplicates := duplicateOccurrences
    headers := exportedHeaders
    lower := lowerCopies
    parts := parts.size
    bytes := bytes }

/-- The owned array is consumed before any raw region is freed. The generated
C ownership order is reviewed separately; this helper never returns raw data. -/
@[noinline, export canonical_witness_release_module_parts_v5]
unsafe def releaseModuleParts (parts : Array (ModuleData × CompactedRegion)) : IO Unit := do
  let regions := parts.map (fun p => p.2)
  regions.forM CompactedRegion.free

private unsafe def withModuleParts (paths : Array System.FilePath)
    (act : Array (ModuleData × CompactedRegion) → IO ModuleScan) : IO ModuleScan := do
  let parts ← readModuleDataParts paths
  try act parts finally releaseModuleParts parts

/-- Same complete scanner, explicit fixed GLOBAL module/parts list. No new environment import. -/
unsafe def auditNames (env : Environment) (reachable : NameSet) (manifest : Json) : IO Result := do
  unless env.header.trustLevel == 0 do throw <| IO.userError "Canonical witness context is not trust zero"
  let modules ← IO.ofExcept (manifest.getObjVal? "modules" >>= Json.getArr?)
  let expectedModules ← IO.ofExcept (manifest.getObjValAs? Nat "module_count")
  let expectedParts ← IO.ofExcept (manifest.getObjValAs? Nat "part_count")
  Native435ScopeContract.requireImportedManifest manifest
  unless modules.size == expectedModules && expectedParts >= expectedModules do
    throw <| IO.userError "GLOBAL witness manifest scope differs"
  let mut witnesses : NameSet := {}
  let mut visitedModules : NameSet := {}
  let mut completeRecordsScanned := 0
  let mut completeOccurrences := 0
  let mut duplicateOccurrences := 0
  let mut exportedHeaders := 0
  let mut lowerCopies := 0
  let mut scannedParts := 0
  let mut scannedBytes := 0
  let mut peakModuleBytes := 0
  for row in modules do
    let moduleText ← IO.ofExcept (row.getObjValAs? String "module")
    let moduleName := (moduleText.splitOn ".").foldl (fun n p => Name.str n p) Name.anonymous
    if visitedModules.contains moduleName then throw <| IO.userError "Duplicate GLOBAL module name"
    visitedModules := visitedModules.insert moduleName
    let ordinary ← IO.ofExcept (row.getObjValAs? String "ordinary")
    unless (← findOLean moduleName).toString == ordinary do
      throw <| IO.userError s!"GLOBAL actual ordinary route differs: {moduleName}"
    let expected ← IO.ofExcept (row.getObjValAs? (Array String) "parts")
    let hashes ← IO.ofExcept (row.getObjValAs? (Array String) "parts_sha256")
    unless hashes.size == expected.size && hashes.all (fun h => h.length == 64) do
      throw <| IO.userError "GLOBAL parts have incomplete inherited byte pins"
    let paths ← objectParts moduleName
    unless paths.map (fun p => p.toString) == expected do
      throw <| IO.userError s!"GLOBAL complete available part routes/order differ: {moduleName}"
    for path in paths do
      qualifiedPart path manifest
    let result ← withModuleParts paths (scanModule env reachable witnesses moduleName paths)
    witnesses := result.witnesses
    completeRecordsScanned := completeRecordsScanned + result.records
    completeOccurrences := completeOccurrences + result.occurrences
    duplicateOccurrences := duplicateOccurrences + result.duplicates
    exportedHeaders := exportedHeaders + result.headers
    lowerCopies := lowerCopies + result.lower
    scannedParts := scannedParts + result.parts
    scannedBytes := scannedBytes + result.bytes
    peakModuleBytes := max peakModuleBytes result.bytes
  for name in reachable.toList do
    unless witnesses.contains name do
      throw <| IO.userError s!"Required typed name lacks GLOBAL complete witness: {name}"
  unless witnesses.toList.length == reachable.toList.length && scannedParts == expectedParts do
    throw <| IO.userError "GLOBAL witness/part inventory differs"
  IO.println s!"GLOBAL_WITNESS_REACHABLE {reachable.toList.length} OCCURRENCES {completeOccurrences} DUPLICATES {duplicateOccurrences}"
  IO.println "GLOBAL_ALL_REQUIRED_COMPLETE_LITERAL_WITNESSES_PASS"
  return {
    original := env
    scannedParts := scannedParts
    scannedBytes := scannedBytes
    peakModuleBytes := peakModuleBytes
    reachable := reachable
    witnesses := witnesses
    modules := visitedModules.toList.length
    completeRecordsScanned := completeRecordsScanned
    completeReachableOccurrences := completeOccurrences
    identicalCompleteDuplicates := duplicateOccurrences
    exportedHeaders := exportedHeaders
    lowerCompleteCopies := lowerCopies }

end CanonicalCompleteWitness
