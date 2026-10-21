import OfficialReplayModuleBatches
import ReplayControlsAndAxioms753
import ProjectionReferenceV2
import ImportedRawReachableV2
import Std3Containment
import CanonicalCompleteWitness
import SingleEnvironmentRaw
open Lean
namespace SingleEnvironmentContext
open SingleEnvironmentRaw
abbrev CIMap := Std.HashMap Name ConstantInfo

def nameOf (s : String) : Name :=
  (s.splitOn ".").foldl (fun n t => Name.str n t) Name.anonymous

def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def strings (j : Json) (key : String) : IO (Array String) :=
  IO.ofExcept (j.getObjValAs? (Array String) key)

def text (j : Json) (key : String) : IO String :=
  IO.ofExcept (j.getObjValAs? String key)

def number (j : Json) (key : String) : IO Nat :=
  IO.ofExcept (j.getObjValAs? Nat key)

def flag (j : Json) (key : String) : IO Unit := do
  unless (← IO.ofExcept (j.getObjValAs? Bool key)) do
    throw <| IO.userError s!"Required certificate predicate false: {key}"

def rows (j : Json) (key : String) : IO (Array Json) :=
  IO.ofExcept (j.getObjVal? key >>= Json.getArr?)

/-- Every actual import, including transitive PROJECT imports, has its exact
qualified ordinary and all serialized parts. No alternate object namespace. -/
def qualify (env : Environment) (probe : Json) : IO Unit := do
  unless env.header.trustLevel == 0 do throw <| IO.userError "Nonzero context trust"
  let ordinary ← IO.ofExcept (probe.getObjVal? "ordinary_paths")
  let parts ← IO.ofExcept (probe.getObjVal? "module_parts")
  for mod in env.allImportedModuleNames do
    let expected ← IO.ofExcept (ordinary.getObjValAs? String mod.toString)
    let actual ← findOLean mod
    unless actual.toString == expected do
      throw <| IO.userError s!"Actual ordinary differs from global qualified route: {mod}"
    unless (← IO.FS.realPath actual) == (← IO.FS.realPath expected) do
      throw <| IO.userError "Actual ordinary physical identity differs"
    let expectedParts ← IO.ofExcept (parts.getObjValAs? (Array String) mod.toString)
    let actualParts ← IndependentImportedRawReachableV2.objectParts mod
    unless actualParts.map (fun p => p.toString) == expectedParts do
      throw <| IO.userError s!"Complete serialized parts differ: {mod}"
    for p in actualParts do
      CanonicalCompleteWitness.qualifiedPart p probe

def checkProjectHeaders (raw : IndependentRawOLean.Result) (headers : Array Json)
    (projectUniverse : Array Name) : IO Unit := do
  for fm in raw.modules do
    if !projectUniverse.contains fm.moduleName then continue
    let some row := headers.find? (fun r => (r.getObjValAs? String "module").toOption == some fm.moduleName.toString) |
      throw <| IO.userError "Current actual PROJECT source header absent"
    let isModule ← IO.ofExcept (row.getObjValAs? Bool "isModule")
    let mut imports : Array Import := #[]
    for imp in (← rows row "imports") do
      let n ← text imp "module"
      let a ← IO.ofExcept (imp.getObjValAs? Bool "importAll")
      let e ← IO.ofExcept (imp.getObjValAs? Bool "isExported")
      let m ← IO.ofExcept (imp.getObjValAs? Bool "isMeta")
      imports := imports.push {module := nameOf n, importAll := a, isExported := e, isMeta := m}
    unless fm.data.isModule == isModule && fm.data.imports == imports do
      throw <| IO.userError s!"Serialized/source header or flags differ: {fm.moduleName}"

/-- Preserve the ordered outside-scope import prefix and every serialized flag.
The frozen header contract is checked against actual complete RAW headers before
any result is admitted. Reference uses this prefix before the current scope, so
first-owner classification agrees with the independently constructed clean base. -/
def externalImports (headers : Array Json) (scope : Array Name) : IO (Array Import) := do
  let mut imports : Array Import := #[]
  let mut seen : NameSet := {}
  for mod in scope do
    if seen.contains mod then throw <| IO.userError "Repeated scope in external-import prefix"
    seen := seen.insert mod
    let candidates := headers.filter (fun r =>
      (r.getObjValAs? String "module").toOption == some mod.toString)
    unless candidates.size == 1 do
      throw <| IO.userError "Missing/ambiguous frozen header in external-import prefix"
    let some row := candidates[0]? | throw <| IO.userError "Frozen external-import header absent"
    for imp in (← rows row "imports") do
      let n ← text imp "module"
      let a ← IO.ofExcept (imp.getObjValAs? Bool "importAll")
      let e ← IO.ofExcept (imp.getObjValAs? Bool "isExported")
      let m ← IO.ofExcept (imp.getObjValAs? Bool "isMeta")
      let entry : Import := {module := nameOf n, importAll := a, isExported := e, isMeta := m}
      if !scope.contains entry.module then imports := imports.push entry
  return imports

/-- The same ordered prefix, independently read from actual serialized headers. -/
def serializedExternalImports (raw : IndependentRawOLean.Result)
    (scope : Array Name) : Array Import := Id.run do
  let mut imports : Array Import := #[]
  for fm in raw.modules do
    for imp in fm.data.imports do
      if !scope.contains imp.module then imports := imports.push imp
  return imports

/-- The current frozen RAW uses the SAME ordinary and COMPLETE official prefix
selected by the global W manifest. No name/hash-only occurrence bridge. -/
def currentRawCanonicalRoutes (raw : IndependentRawOLean.Result) (manifest : Json)
    (scope : Array Name) : IO Nat := do
  let entries ← rows manifest "modules"
  let mut matched := 0
  for fm in raw.modules do
    unless scope.contains fm.moduleName do
      throw <| IO.userError "Current435 RAW module is outside exact selected scope"
    let candidates := entries.filter (fun row =>
      (row.getObjValAs? String "module").toOption == some fm.moduleName.toString)
    unless candidates.size == 1 do throw <| IO.userError "Ambiguous current RAW global W row"
    let some row := candidates[0]? | throw <| IO.userError "Current RAW global W row absent"
    let ordinary ← text row "ordinary"
    let expectedParts ← strings row "parts"
    unless expectedParts == fm.paths.map (fun part => part.toString) &&
        fm.parts.size == fm.paths.size do
      throw <| IO.userError "Current435 retained RAW prefix differs from frozen W parts"
    let actual ← findOLean fm.moduleName
    let physical ← IO.FS.realPath actual
    unless actual.toString == ordinary && physical == (← IO.FS.realPath ordinary) &&
        fm.objectPath == physical do
      throw <| IO.userError "Current RAW/global W ordinary physical route differs"
    let parts ← IndependentImportedRawReachableV2.objectParts fm.moduleName
    unless parts.map (fun part => part.toString) == expectedParts do
      throw <| IO.userError "Current RAW/global W complete parts/order differs"
    unless parts == fm.paths do
      throw <| IO.userError "Current435 RAW/global W retained part physical identity differs"
    for h : i in [:parts.size] do
      unless parts[i] == (← IO.FS.realPath expectedParts[i]!) do
        throw <| IO.userError "Current435 RAW/global W part resolved route differs"
    matched := matched + 1
  unless matched == scope.size do throw <| IO.userError "Current RAW global W module count differs"
  return matched

def replayBatches (id : String) (scope : Array Name) (raw : IndependentRawOLean.Result)
    (certified : CIMap) (base : Environment) : IO Environment := do
  IndependentRawOLean.requireReplayInventory raw raw.raw
  unless raw.raw.size == raw.owned.size + certified.size do
    throw <| IO.userError "RAW owned/external partition is not exhaustive and disjoint"
  let mut seenModules : NameSet := {}
  let mut submitted : CIMap := {}
  let mut checked := base
  let mut duplicateOccurrences := 0
  let mut retentionChecks := 0
  let mut replayed : NameSet := {}
  for moduleName in scope do
    if seenModules.contains moduleName then throw <| IO.userError "Repeated replay module"
    seenModules := seenModules.insert moduleName
    let some frozen := raw.modules.find? (fun m => m.moduleName == moduleName) |
      throw <| IO.userError "Replay module absent from complete frozen RAW"
    for dep in frozen.data.imports do
      if scope.contains dep.module && !seenModules.contains dep.module then
        throw <| IO.userError "Replay module dependency is not already checked"
    let mut batch : CIMap := {}
    for sourceCI in frozen.data.constants do
      let some ci := raw.raw[sourceCI.name]? | throw <| IO.userError "Serialized occurrence absent from RAW union"
      unless IndependentRawOLean.sameConstantInfo sourceCI ci do
        throw <| IO.userError "Serialized occurrence/full RAW union mismatch"
      if !raw.owned.contains ci.name then
        let some externalCI := certified[ci.name]? | throw <| IO.userError "Uncertified external occurrence"
        unless IndependentRawOLean.sameConstantInfo ci externalCI do throw <| IO.userError "External occurrence CI mismatch"
      if let some prior := submitted[ci.name]? then
        unless IndependentRawOLean.sameConstantInfo prior ci do throw <| IO.userError "Conflicting duplicate occurrence"
        duplicateOccurrences := duplicateOccurrences + 1
      else
        submitted := submitted.insert ci.name ci
        if raw.owned.contains ci.name then batch := batch.insert ci.name ci
    let priorKernel := checked.toKernelEnv
    checked := Environment.ofKernelEnv priorKernel
    unless checked.header.trustLevel == 0 do throw <| IO.userError "Checkpoint is not trust zero"
    for (name, ci) in submitted.toList do
      if !batch.contains name then
        let some prior := priorKernel.find? name | throw <| IO.userError "Prior checked occurrence missing"
        let some current := checked.toKernelEnv.find? name | throw <| IO.userError "Checkpoint lost prior checked CI"
        unless IndependentRawOLean.sameConstantInfo ci prior && IndependentRawOLean.sameConstantInfo prior current do
          throw <| IO.userError "Checkpoint changed prior full CI"
        retentionChecks := retentionChecks + 1
    for (name, _) in batch.toList do
      if (checked.toKernelEnv.find? name).isSome then throw <| IO.userError "Unreplayed local CI already in base"
    let nextKernel ← checked.toKernelEnv.replay batch
    checked := Environment.ofKernelEnv nextKernel
    for (name, ci) in batch.toList do
      let some finalCI := checked.toKernelEnv.find? name | throw <| IO.userError "Official replay omitted a local CI"
      unless IndependentRawOLean.sameConstantInfo ci finalCI do throw <| IO.userError "Official replay changed literal CI"
      if replayed.contains name then throw <| IO.userError "Unique CI submitted to kernel twice"
      replayed := replayed.insert name
      IO.println s!"CONTEXT_KERNEL_SUBMITTED_ROOT {id} {name}"
    IO.println s!"OFFICIAL_REPLAY_MODULE_BATCH_PASS {moduleName} {batch.size}"
  unless submitted.size == raw.raw.size && duplicateOccurrences == raw.duplicateOccurrences &&
      replayed.toList.length == raw.owned.size do throw <| IO.userError "Replay occurrence conservation failed"
  for (name, ci) in raw.raw.toList do
    let some recorded := submitted[name]? | throw <| IO.userError "RAW unique CI was not accounted for"
    let some finalCI := checked.toKernelEnv.find? name | throw <| IO.userError "Final assembled checked CI missing"
    unless IndependentRawOLean.sameConstantInfo ci recorded && IndependentRawOLean.sameConstantInfo recorded finalCI do
      throw <| IO.userError "Final context-assigned full CI mismatch"
  IO.println s!"OFFICIAL_REPLAY_CHECKPOINT_LITERAL_RETENTION_CHECKS {retentionChecks}"
  IO.println s!"CONTEXT_CHECKPOINT_LITERAL_RETENTION_CHECKS {id} {retentionChecks}"
  IO.println s!"OFFICIAL_REPLAY_BATCHES {scope.size}"
  IO.println s!"OFFICIAL_REPLAY_BATCH_UNIQUE_DECLARATIONS {submitted.size}"
  IO.println s!"OFFICIAL_REPLAY_BATCH_IDENTICAL_DUPLICATE_OCCURRENCES {duplicateOccurrences}"
  return checked

/-- General boundary traversal uses the same actual-kernel fullStored/V2 and
official-edge containment checks. Boundary starting names may include the three
allowed axioms, unlike selected mathematical RAW roots. No other axiom is allowed. -/
def boundaryClosure (env : Environment) (starting : NameSet) : IO NameSet := do
  unless env.header.trustLevel == 0 && !starting.isEmpty do
    throw <| IO.userError "Empty/nonzero-trust boundary"
  let mut todo := starting.toList.toArray
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.toKernelEnv.find? name | throw <| IO.userError s!"Boundary CI absent: {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError "Unsafe/partial boundary CI"
    if ci.isAxiom && !#[`propext, `Classical.choice, `Quot.sound].contains name then
      throw <| IO.userError "Non-Std3 boundary axiom"
    let legacy := IndependentRawOLeanClosure.fullStoredDependencies ci
    for dep in (Std3Containment.officialEdges ci).toList do
      unless legacy.contains dep do throw <| IO.userError "Official boundary edge absent from fullStored"
    let refs ← IndependentProjectionReferenceV2.fullStoredDependencies ci
    for dep in refs.toList do
      if !seen.contains dep then todo := todo.push dep
  return seen

def checkOneHeader (mod : Name) (data : ModuleData) (region : CompactedRegion)
    (file : System.FilePath) (headers : Array Json) (projectUniverse : Array Name) : IO Unit := do
  let temporary : IndependentRawOLean.Result := {
    modules := #[{moduleName := mod, objectPath := file, data := data, region := region}]
    externalModules := #[]
    raw := {}
    owned := {}
    rawOccurrences := 0
    duplicateOccurrences := 0
    maskedNames := #[]
    extraMetadataNames := 0
  }
  checkProjectHeaders temporary headers projectUniverse

/-- Retains ONLY actual base CIs/Names, never deserialized parts. The same
reviewed owned-array release primitive frees scratch parts after the callback. -/
private unsafe def withProjectParts (paths : Array System.FilePath)
    (act : Array (ModuleData × CompactedRegion) → IO CIMap) : IO CIMap := do
  let parts ← readModuleDataParts paths
  try act parts finally IndependentImportedRawReachableV2.releaseModuleParts parts

unsafe def actualProjectRoots (base : Environment) (mod : Name) (witness : Json)
    (headers : Array Json) (projectUniverse : Array Name) : IO CIMap := do
  let allowed ← readNames witness "typed_raw_names"
  let owners ← readOwners witness
  let file ← IO.FS.realPath (← findOLean mod)
  let paths ← IndependentImportedRawReachableV2.objectParts mod
  withProjectParts paths (fun parts => do
    let (data, region) ← IndependentRawOLean.validateCompleteParts paths parts
    checkOneHeader mod data region file headers projectUniverse
    let mut names : NameSet := {}
    let mut result : CIMap := {}
    for (name, ci) in data.constNames.zip data.constants do
      unless name == ci.name && !names.contains name do
        throw <| IO.userError "Earlier PROJECT complete key/name or duplicate conflict"
      names := names.insert name
      unless allowed.contains name do throw <| IO.userError "Earlier serialized occurrence not in certified scope"
      let some expectedOwner := owners[name]? | throw <| IO.userError "Earlier reference owner missing"
      let some actual := base.toKernelEnv.find? name | throw <| IO.userError "Earlier occurrence absent from actual base"
      unless IndependentRawOLean.sameConstantInfo ci actual do
        throw <| IO.userError "Earlier serialized occurrence/base fullCI differs"
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError "Earlier PROJECT RAW safety/axiom violation"
      match ci with
      | .quotInfo _ => throw <| IO.userError "Earlier PROJECT RAW quotient"
      | _ => pure ()
      -- Both key and value below come from the still-live base, not parts.
      result := result.insert actual.name actual
    return result
  )

structure BoundaryGroup where
  certificate : Json
  roots : CIMap

def certificateWitness (certificate : Json) : IO Json := do
  flag certificate "genuine_closed_kernel_certificate"
  flag certificate "genuine_original_W_reference_certificate"
  let witness ← readJson (← text certificate "witness_reference_linux")
  flag witness "original_to_all_required_global_complete_occurrences_literal_CI"
  unless (← strings witness "module_order") == (← strings certificate "module_order") &&
      (← text witness "canonical_manifest_sha256") == (← text certificate "canonical_manifest_sha256") do
    throw <| IO.userError "Earlier certificate original scope/common-W identity differs"
  return witness

/-- No prior original environment is imported. Every actual transitive PROJECT
occurrence belongs to exactly one earlier genuine certificate. Actual base
dependency closures must be contained in that certificate's W-bound closure. -/
unsafe def qualifySingleBase (base : Environment) (raw : IndependentRawOLean.Result)
    (reference cfg registry probe manifest : Json) (scope projectUniverse : Array Name)
    (headers : Array Json) : IO (CIMap × NameSet × CanonicalCompleteWitness.Result) := do
  qualify base probe
  let current ← number cfg "sequence"
  let certificates ← rows registry "certificates"
  let referenceNames ← readNames reference "typed_V2_closure_names"
  let owners ← readOwners reference
  let mut boundaryRoots : NameSet := {}
  for name in referenceNames.toList do
    if raw.owned.contains name then continue
    unless (base.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Nonlocal original closure name missing from clean base: {name}"
    boundaryRoots := boundaryRoots.insert name
  let mut coveredModules : NameSet := {}
  let mut groups : Array BoundaryGroup := #[]
  for certificate in certificates do
    unless (← number certificate "sequence") < current do
      throw <| IO.userError "Certificate dependency is not strictly earlier"
    unless (← text certificate "canonical_manifest_sha256") == (← text cfg "canonical_manifest_sha256") do
      throw <| IO.userError "Earlier certificate uses a different canonical complete witness manifest"
    let modules := (← strings certificate "module_order").map nameOf
    let required := base.allImportedModuleNames.filter (fun n => projectUniverse.contains n && modules.contains n)
    let mut groupRoots : CIMap := {}
    if !required.isEmpty then
      let witness ← certificateWitness certificate
      for mod in required do
        if coveredModules.contains mod then throw <| IO.userError "Earlier PROJECT module has ambiguous certificate"
        coveredModules := coveredModules.insert mod
        let roots ← actualProjectRoots base mod witness headers projectUniverse
        for (name, ci) in roots.toList do
          groupRoots := groupRoots.insert name ci
          boundaryRoots := boundaryRoots.insert name
    groups := groups.push {certificate := certificate, roots := groupRoots}
  for mod in base.allImportedModuleNames do
    if scope.contains mod then throw <| IO.userError "Current module leaked into clean base"
    if projectUniverse.contains mod && !coveredModules.contains mod then
      throw <| IO.userError s!"Actual PROJECT ancestor has no earlier certificate: {mod}"
  let mut certified : CIMap := {}
  for name in raw.maskedNames do
    let some owner := owners[name]? | throw <| IO.userError "Masked reference owner missing"
    let some expected := raw.raw[name]? | throw <| IO.userError "Masked RAW absent"
    let some actual := base.toKernelEnv.find? name | throw <| IO.userError "Masked RAW absent from clean base"
    unless IndependentRawOLean.sameConstantInfo expected actual do
      throw <| IO.userError "Masked RAW/clean-base complete CI differs"
    certified := certified.insert actual.name actual
    boundaryRoots := boundaryRoots.insert actual.name
  for (name, _) in raw.owned.toList do
    if (base.toKernelEnv.find? name).isSome then throw <| IO.userError "Unreplayed local RAW already present"
  let baseClosure ← boundaryClosure base boundaryRoots
  -- Selected-owner boundaries reached by ANY required base root are qualified,
  -- including roots of PROJECT ancestors unused by the current proof itself.
  let mut selectedOwners : Array (Name × Name) := #[]
  for ext in (← rows cfg "global_selected_external_roots") do
    let name := nameOf (← text ext "name")
    if baseClosure.contains name then
      selectedOwners := selectedOwners.push (name, nameOf (← text ext "owner"))
  for name in raw.maskedNames do
    let some owner := owners[name]? | throw <| IO.userError "Masked owner missing"
    if !(selectedOwners.any (fun pair => pair.1 == name)) then
      selectedOwners := selectedOwners.push (name, owner)
  for (name, owner) in selectedOwners do
    let mut assignments := 0
    for i in [:groups.size] do
      let some group := groups[i]? | throw <| IO.userError "Internal boundary group index absent"
      let modules := (← strings group.certificate "module_order").map nameOf
      if !modules.contains owner then continue
      let witness ← certificateWitness group.certificate
      unless (← readNames witness "typed_owned_names").contains name do
        throw <| IO.userError "Selected owner certificate did not independently submit this name"
      let some ci := base.toKernelEnv.find? name | throw <| IO.userError "Selected boundary root missing"
      groups := groups.set! i {group with roots := group.roots.insert ci.name ci}
      assignments := assignments + 1
    unless assignments == 1 do throw <| IO.userError "Selected owner boundary missing or ambiguous certificate"
  let mut coveredGroups := 0
  for group in groups do
    if group.roots.isEmpty then continue
    let witness ← certificateWitness group.certificate
    let earlierNames ← readNames witness "typed_V2_closure_names"
    let actualNames ← boundaryClosure base (rootNames group.roots)
    for name in actualNames.toList do
      unless earlierNames.contains name do
        throw <| IO.userError s!"Actual base dependency escapes earlier literal-W certificate: {name}"
    coveredGroups := coveredGroups + 1
  let result ← CanonicalCompleteWitness.auditNames base baseClosure manifest
  unless namesEqual result.reachable baseClosure do throw <| IO.userError "Base witness typed name-set differs"
  IO.println s!"SINGLE_ENV_BASE_WITNESS_EARLIER_CERTIFICATES_PASS {coveredModules.toList.length} {coveredGroups} {baseClosure.toList.length}"
  return (certified, baseClosure, result)

def witnessSummary (value : CanonicalCompleteWitness.Result) : Json := Json.mkObj [
  ("modules", toJson value.modules), ("parts", toJson value.scannedParts),
  ("bytes", toJson value.scannedBytes), ("complete_records", toJson value.completeRecordsScanned),
  ("reachable_occurrences", toJson value.completeReachableOccurrences),
  ("identical_complete_duplicates", toJson value.identicalCompleteDuplicates),
  ("lower_headers", toJson value.exportedHeaders), ("lower_complete_copies", toJson value.lowerCompleteCopies)]

unsafe def run (phase configFile registryFile outputRoot : String) : IO Unit := do
  let cfg ← readJson configFile
  let registry ← readJson registryFile
  flag registry "qualified_Std3_containment_actual_reference_control"
  let modules := (← strings cfg "module_order").map nameOf
  if modules.isEmpty then throw <| IO.userError "Empty context scope"
  let index ← readJson (← text cfg "current_index")
  let projectUniverse := (← strings index "topological_order").map nameOf
  let probe ← readJson (← text cfg "qualified_probe")
  let manifest ← readJson (← text cfg "canonical_witness_manifest")
  let headers ← IO.ofExcept ((Json.parse (← IO.FS.readFile (← text cfg "actual_source_headers"))) >>= Json.getArr?)
  let out := System.FilePath.mk outputRoot
  if phase == "reference" then
    -- One full import: clean-base dependencies first, then the same current scope.
    let imports ← externalImports headers modules
    let original ← importModules (imports ++ modules.map fun n => {module := n}) {} 0 (loadExts := false)
    qualify original probe
    let raw ← IndependentRawOLean.reconcile original modules (← text cfg "object_root")
    let currentRawRoutes ← currentRawCanonicalRoutes raw manifest modules
    checkProjectHeaders raw headers projectUniverse
    unless imports == serializedExternalImports raw modules do
      throw <| IO.userError "Reference prefix differs from actual serialized outside-scope imports"
    IndependentRawOLean.requireReplayInventory raw raw.raw
    let stored ← Std3Containment.audit original raw.raw
    IndependentProjectionReferenceV2.auditAndCompare original raw.raw (out / "projection")
    let closure ← IndependentProjectionReferenceV2.closure original raw.raw true
    let witness ← CanonicalCompleteWitness.auditNames original closure.names manifest
    let pairs ← ownerPairs original raw
    IO.FS.writeFile (out / "WITNESS_REFERENCE_RESULT.json") ((Json.mkObj [
      ("id", toJson (← text cfg "id")), ("module_order", toJson (← strings cfg "module_order")),
      ("raw_unique", toJson raw.raw.size), ("raw_occurrences", toJson raw.rawOccurrences),
      ("duplicate_occurrences", toJson raw.duplicateOccurrences), ("kernel_owned", toJson raw.owned.size),
      ("raw_names", toJson (IndependentProjectionReferenceV2.sortedNames (rootNames raw.raw))),
      ("typed_raw_names", Json.arr (encodedNames (rootNames raw.raw))),
      ("typed_owned_names", Json.arr (encodedNames (rootNames raw.owned))),
      ("typed_raw_owner_pairs", Json.arr pairs), ("typed_occurrence_catalog", Json.arr (typedCatalog raw)),
      ("typed_stored_closure_names", Json.arr (encodedNames stored.names)),
      ("typed_V2_closure_names", Json.arr (encodedNames closure.names)),
      ("stored_closure_names", toJson stored.names.toList.length),
      ("canonical_manifest_sha256", toJson (← text cfg "canonical_manifest_sha256")),
      ("global_witness", witnessSummary witness),
      ("current_RAW_canonical_complete_physical_modules", toJson currentRawRoutes),
      ("current_RAW_canonical_ordinary_complete_parts_matched", toJson true),
      ("original_fullCI_safe_total_Std3_containment_V1V2", toJson true),
      ("original_to_all_required_global_complete_occurrences_literal_CI", toJson true),
      ("independent_kernel_replay", toJson false), ("complete_imported_body_reaudit", toJson false),
      ("whole772_acceptance", toJson false)]).pretty ++ "\n")
    IndependentRawOLean.retainRegions raw
    IO.println "SINGLE_ENV_ORIGINAL_CANONICAL_WITNESS_PASS"
  else if phase == "kernel" then
    -- No original or prior-reference import is performed in this branch.
    let reference ← readJson (← text cfg "reference_result")
    flag reference "original_fullCI_safe_total_Std3_containment_V1V2"
    flag reference "original_to_all_required_global_complete_occurrences_literal_CI"
    unless (← strings reference "module_order") == (← strings cfg "module_order") &&
        (← text reference "canonical_manifest_sha256") == (← text cfg "canonical_manifest_sha256") do
      throw <| IO.userError "Reference scope/common witness manifest differs"
    let raw ← SingleEnvironmentRaw.decode modules (← text cfg "object_root") reference
    let currentRawRoutes ← currentRawCanonicalRoutes raw manifest modules
    checkProjectHeaders raw headers projectUniverse
    let imports ← externalImports headers modules
    unless imports == serializedExternalImports raw modules do
      throw <| IO.userError "Kernel prefix differs from actual serialized outside-scope imports"
    let base ← importModules imports {} 0 (loadExts := false)
    let (certified, baseNames, preWitness) ← qualifySingleBase base raw reference cfg registry probe manifest modules projectUniverse headers
    IndependentReplayControlsAndAxioms753.kernelControls base
    let before := base.toKernelEnv
    let assembled := Environment.ofKernelEnv before
    unless assembled.header.trustLevel == 0 && assembled.toKernelEnv.constants.toList.length == before.constants.toList.length do
      throw <| IO.userError "Identity checkpoint altered trust/count"
    for (name, ci) in before.constants.toList do
      let some actual := assembled.toKernelEnv.find? name | throw <| IO.userError "Identity checkpoint lost key"
      unless IndependentRawOLean.sameConstantInfo ci actual do throw <| IO.userError "Identity checkpoint altered literal CI"
    let checked ← replayBatches (← text cfg "id") modules raw certified assembled
    let stored ← Std3Containment.audit checked raw.raw
    IndependentProjectionReferenceV2.auditAndCompare checked raw.raw (out / "projection")
    let closure ← IndependentProjectionReferenceV2.closure checked raw.raw true
    unless namesEqual stored.names (← readNames reference "typed_stored_closure_names") &&
        namesEqual closure.names (← readNames reference "typed_V2_closure_names") do
      throw <| IO.userError "Original/actual returned typed fullStored/V2 closure sets differ"
    let required := closure.names ++ baseNames
    let postNames ← boundaryClosure checked required
    unless namesEqual required postNames do throw <| IO.userError "Returned boundary acquired unqualified dependency"
    -- B was checked against every complete W occurrence before replay. Retain
    -- every actual B CI literally; L is the same frozen RAW checked per occurrence.
    let mut baseRetentionChecks := 0
    for name in baseNames.toList do
      let some prior := before.find? name | throw <| IO.userError "Pre-base boundary CI lost"
      let some actual := checked.toKernelEnv.find? name | throw <| IO.userError "Returned base boundary CI lost"
      unless IndependentRawOLean.sameConstantInfo prior actual do
        throw <| IO.userError "Returned base boundary literal CI changed"
      baseRetentionChecks := baseRetentionChecks + 1
    let mut ownedRequired := 0
    let mut baseRequired := 0
    for name in postNames.toList do
      if raw.owned.contains name then
        if baseNames.contains name then throw <| IO.userError "Owned/base boundary overlap"
        ownedRequired := ownedRequired + 1
      else if baseNames.contains name then
        baseRequired := baseRequired + 1
      else throw <| IO.userError "Returned required CI has no owned-or-retained-W provenance"
    unless baseRetentionChecks == baseNames.toList.length &&
        ownedRequired + baseRequired == postNames.toList.length do
      throw <| IO.userError "Returned literal transitivity coverage is incomplete"
    IO.FS.writeFile (out / "KERNEL_RESULT.json") ((Json.mkObj [
      ("id", toJson (← text cfg "id")), ("module_order", toJson (← strings cfg "module_order")),
      ("raw_unique", toJson raw.raw.size), ("raw_occurrences", toJson raw.rawOccurrences),
      ("duplicate_occurrences", toJson raw.duplicateOccurrences), ("kernel_owned", toJson raw.owned.size),
      ("certified_existing_external", toJson certified.size),
      ("typed_raw_names", Json.arr (encodedNames (rootNames raw.raw))),
      ("typed_owned_names", Json.arr (encodedNames (rootNames raw.owned))),
      ("typed_occurrence_catalog", Json.arr (typedCatalog raw)),
      ("typed_V2_closure_names", Json.arr (encodedNames closure.names)),
      ("typed_stored_closure_names", Json.arr (encodedNames stored.names)),
      ("typed_base_boundary_names", Json.arr (encodedNames baseNames)),
      ("pre_base_global_witness", witnessSummary preWitness),
      ("post_global_W_scan_performed", toJson false),
      ("post_literal_base_retention_checks", toJson baseRetentionChecks),
      ("post_required_owned_names", toJson ownedRequired),
      ("post_required_base_names", toJson baseRequired),
      ("typed_post_required_names", Json.arr (encodedNames postNames)),
      ("current_RAW_canonical_complete_physical_modules", toJson currentRawRoutes),
      ("current_RAW_canonical_ordinary_complete_parts_matched", toJson true),
      ("returned_required_owned_or_retained_base_literal_CI_coverage", toJson true),
      ("canonical_manifest_sha256", toJson (← text cfg "canonical_manifest_sha256")),
      ("single_full_imported_environment_no_prior_reference_imports", toJson true),
      ("all_transitive_PROJECT_base_occurrences_have_earlier_replay_certificates", toJson true),
      ("all_earlier_boundary_closures_contained_in_W_bound_certificates", toJson true),
      ("base_before_replay_all_required_complete_literal_W_pass", toJson true),
      ("official_kernel_every_local_RAW_and_every_duplicate_accounted", toJson true),
      ("returned_fullCI_safe_total_Std3_containment_V1V2", toJson true),
      ("original_equals_W_equals_actual_returned_fullCI", toJson true),
      ("positive_negative_literal_controls", toJson true),
      ("aliases", toJson (#[] : Array String)),
      ("complete_imported_body_reaudit", toJson false), ("whole772_acceptance", toJson false)]).pretty ++ "\n")
    IndependentRawOLean.retainRegions raw
    IO.println "SINGLE_ENV_ALL_OCCURRENCES_RETURNED_KERNEL_WITNESS_PASS"
  else throw <| IO.userError "Phase must be reference or kernel"

end SingleEnvironmentContext

unsafe def main (args : List String) : IO UInt32 := do
  try
    initSearchPath (← getBuildDir)
    let [phase, configFile, registryFile, outputRoot] := args |
      throw <| IO.userError "Expected phase/config/registry/output"
    SingleEnvironmentContext.run phase configFile registryFile outputRoot
    return (0 : UInt32)
  catch error =>
    IO.eprintln s!"SINGLE_ENV_CONTEXT_FAIL {error}"
    return (1 : UInt32)

