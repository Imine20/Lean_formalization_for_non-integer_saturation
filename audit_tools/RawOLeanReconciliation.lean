import Lean
/-! Strict complete raw legacy .olean reconciliation. No compacted region is freed.
Module-system or multipart objects are rejected rather than silently omitted. -/
open Lean
namespace IndependentRawOLean

def sameBase (a b : ConstantVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && Expr.equal a.type b.type

def sameQuotKind : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

def sameRule (a b : RecursorRule) : Bool :=
  a.ctor == b.ctor && a.nfields == b.nfields && Expr.equal a.rhs b.rhs

def sameRules : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | a::as, b::bs => sameRule a b && sameRules as bs
  | _, _ => false

/-- Every stored field of all eight constructors; Expr.equal compares literal AST,
including binder names/annotations. Derived record BEq alone is insufficient. -/
def sameConstantInfo : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b =>
    sameBase a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b =>
    sameBase a.toConstantVal b.toConstantVal && Expr.equal a.value b.value &&
    a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b =>
    sameBase a.toConstantVal b.toConstantVal && Expr.equal a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b =>
    sameBase a.toConstantVal b.toConstantVal && Expr.equal a.value b.value &&
    a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b =>
    sameBase a.toConstantVal b.toConstantVal && sameQuotKind a.kind b.kind
  | .inductInfo a, .inductInfo b =>
    sameBase a.toConstantVal b.toConstantVal && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
    a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
    a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    sameBase a.toConstantVal b.toConstantVal && a.induct == b.induct &&
    a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields &&
    a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b =>
    sameBase a.toConstantVal b.toConstantVal && a.all == b.all &&
    a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
    sameRules a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

structure FrozenModule where
  moduleName : Name
  objectPath : System.FilePath
  data : ModuleData
  region : CompactedRegion

structure Result where
  modules : Array FrozenModule
  externalModules : Array FrozenModule
  raw : Std.HashMap Name ConstantInfo
  owned : Std.HashMap Name ConstantInfo
  rawOccurrences : Nat
  duplicateOccurrences : Nat
  maskedNames : Array Name
  extraMetadataNames : Nat

def normalizedPath (p : System.FilePath) : String :=
  p.toString.replace "\\" "/" |>.toLower

def ownerName? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  return (← env.header.modules[idx]?).module

def isOwned (modules : Array Name) (m : Name) : Bool :=
  modules.contains m

/-- Check ALL serialized occurrences, retain ModuleData plus CompactedRegion,
then reconcile their union against the exact loaded ConstantInfo and ownership. -/
def reconcile (env : Environment) (projectModules : Array Name)
    (expectedRoot : String) : IO Result := do
  if projectModules.isEmpty then
    throw <| IO.userError "Empty raw project module list"
  let mut listed : NameSet := {}
  for mod in projectModules do
    if listed.contains mod then
      throw <| IO.userError s!"Duplicate raw project module listed: {mod}"
    listed := listed.insert mod
  let root ← IO.FS.realPath expectedRoot
  let pathPrefix := normalizedPath root ++ "/"
  let mut frozen : Array FrozenModule := #[]
  let mut raw : Std.HashMap Name ConstantInfo := {}
  let mut origins : Std.HashMap Name Name := {}
  let mut occurrences := 0
  let mut duplicates := 0
  let mut extraNames := 0
  for mod in projectModules do
    unless env.allImportedModuleNames.contains mod do
      throw <| IO.userError s!"Raw module absent from loaded environment: {mod}"
    unless isOwned projectModules mod do
      throw <| IO.userError s!"Listed module excluded by owner selector: {mod}"
    let file ← IO.FS.realPath (← findOLean mod)
    unless (normalizedPath file).startsWith pathPrefix do
      throw <| IO.userError s!"Raw object outside independent root: {mod}: {file}"
    for tier in [OLeanLevel.server, OLeanLevel.private] do
      if ← (tier.adjustFileName file).pathExists then
        throw <| IO.userError s!"Unsupported multipart object; no raw omission allowed: {file}"
    let (data, region) ← readModuleData file
    if data.isModule then
      throw <| IO.userError s!"Unsupported module-system serialization: {mod}"
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"Raw name/constant length mismatch: {mod}"
    let mut localNames : NameSet := {}
    for i in [:data.constants.size] do
      let ci := data.constants[i]!
      unless data.constNames[i]! == ci.name do
        throw <| IO.userError s!"Raw name/constant disagreement: {mod}: index{i}"
      if localNames.contains ci.name then
        throw <| IO.userError s!"Repeated serialized name within module: {mod}: {ci.name}"
      localNames := localNames.insert ci.name
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Raw unsafe/partial declaration: {mod}: {ci.name}"
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"Raw axiom rejected: {mod}: {ci.name}"
      | .quotInfo _ => throw <| IO.userError s!"Unexpected raw quotient: {mod}: {ci.name}"
      | _ => pure ()
      let some loaded := env.find? ci.name |
        throw <| IO.userError s!"Raw declaration absent from loaded environment: {mod}: {ci.name}"
      unless sameConstantInfo ci loaded do
        throw <| IO.userError s!"Raw/loaded full structural mismatch: {mod}: {ci.name}: {kind ci}"
      if let some prior := raw[ci.name]? then
        unless sameConstantInfo ci prior do
          throw <| IO.userError s!"Conflicting project serialized duplicates: {ci.name}"
        duplicates := duplicates + 1
        IO.println s!"RAW_DUPLICATE_EXACT {ci.name} {origins[ci.name]!} {mod}"
      else
        raw := raw.insert ci.name ci
        origins := origins.insert ci.name mod
      occurrences := occurrences + 1
    extraNames := extraNames + data.extraConstNames.size
    IO.println s!"RAW_MODULE {mod} CONSTANTS {data.constants.size} EXTRA_METADATA_NAMES {data.extraConstNames.size}"
    frozen := frozen.push { moduleName := mod, objectPath := file, data, region }
  let mut owned : Std.HashMap Name ConstantInfo := {}
  for (name, ci) in env.constants.toList do
    if (ownerName? env name).any (isOwned projectModules) then
      let some serialized := raw[name]? |
        throw <| IO.userError s!"Loaded project owner absent from raw union: {name}"
      unless sameConstantInfo ci serialized do
        throw <| IO.userError s!"Loaded owner/raw full structural mismatch: {name}"
      owned := owned.insert name ci
  let mut masked : Array Name := #[]
  let mut external : Array FrozenModule := #[]
  for (name, _) in raw.toList do
    if !owned.contains name then
      let some owner := ownerName? env name |
        throw <| IO.userError s!"Raw declaration has no loaded owner: {name}"
      if isOwned projectModules owner then
        throw <| IO.userError s!"Owner selector contradiction: {name}"
      -- Ownership is first-wins, while theorem records may be last-wins.
      -- Compare the ACTUAL serialized first-owner proof, not only the loaded CI.
      let externalFile ← IO.FS.realPath (← findOLean owner)
      for tier in [OLeanLevel.server, OLeanLevel.private] do
        if ← (tier.adjustFileName externalFile).pathExists then
          throw <| IO.userError s!"Unsupported masked-owner multipart object: {owner}"
      let (externalData, externalRegion) ← readModuleData externalFile
      if externalData.isModule then
        throw <| IO.userError s!"Unsupported masked-owner module-system object: {owner}"
      unless externalData.constNames.size == externalData.constants.size do
        throw <| IO.userError s!"Masked owner name/constant length mismatch: {owner}"
      let mut externalProof : Option ConstantInfo := none
      for i in [:externalData.constants.size] do
        let externalCI := externalData.constants[i]!
        unless externalData.constNames[i]! == externalCI.name do
          throw <| IO.userError s!"Masked owner name/constant mismatch: {owner}"
        if externalCI.name == name then
          if externalProof.isSome then
            throw <| IO.userError s!"Repeated masked name in owner serialization: {owner}: {name}"
          externalProof := some externalCI
      let some externalCI := externalProof |
        throw <| IO.userError s!"Masked name absent from actual owner serialized constants: {owner}: {name}"
      unless sameConstantInfo raw[name]! externalCI do
        throw <| IO.userError s!"Project raw/external owner serialized full structural mismatch: {name}: {owner}"
      external := external.push {
        moduleName := owner
        objectPath := externalFile
        data := externalData
        region := externalRegion
      }
      masked := masked.push name
      IO.println s!"RAW_EXTERNALLY_OWNED_EXACT {name} RAW_MODULE {origins[name]!} LOADED_OWNER {owner}"
      IO.println s!"RAW_EXTERNAL_OWNER_SERIALIZED_EXACT {name} {externalFile}"
  for m in frozen do
    for name in m.data.extraConstNames do
      if let some ci := env.find? name then
        unless raw.contains name do
          throw <| IO.userError s!"Extra metadata has kernel CI outside raw union: {m.moduleName}: {name}"
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Unsafe/partial extra-name kernel constant: {name}"
      else
        IO.println s!"RAW_NONKERNEL_EXTRA_METADATA {m.moduleName} {name}"
  IO.println s!"RAW_OCCURRENCES {occurrences}"
  IO.println s!"RAW_UNIQUE_DECLARATIONS {raw.size}"
  IO.println s!"RAW_PROJECT_DUPLICATE_OCCURRENCES {duplicates}"
  IO.println s!"LOADED_OWNER_DECLARATIONS {owned.size}"
  IO.println s!"RAW_EXTERNALLY_OWNED_DECLARATIONS {masked.size}"
  IO.println s!"RAW_EXTRA_METADATA_NAMES {extraNames}"
  IO.println "RAW_ALL_RECORDS_FULL_STRUCTURAL_EQUAL true"
  return {
    modules := frozen
    externalModules := external
    raw := raw
    owned := owned
    rawOccurrences := occurrences
    duplicateOccurrences := duplicates
    maskedNames := masked
    extraMetadataNames := extraNames
  }

/-- Require exact names and full ConstantInfo equality against the ACTUAL map
submitted to replay. A masked declaration may not silently be omitted. -/
def requireReplayInventory (result : Result) (submitted : Std.HashMap Name ConstantInfo) : IO Unit := do
  unless result.raw.size == submitted.size do
    throw <| IO.userError s!"Raw/replayer inventory size mismatch: raw {result.raw.size}, submitted {submitted.size}"
  for (name, ci) in result.raw.toList do
    let some checked := submitted[name]? |
      throw <| IO.userError s!"Serialized declaration omitted by replayer: {name}"
    unless sameConstantInfo ci checked do
      throw <| IO.userError s!"Raw/replayer structural mismatch: {name}"
  for (name, _) in submitted.toList do
    unless result.raw.contains name do
      throw <| IO.userError s!"Replayer declaration absent from raw project union: {name}"
  IO.println s!"RAW_REPLAYER_MEMBERSHIP_EXACT {submitted.size}"

/-- Final explicit use keeps region handles and ModuleData through all checks.
No CompactedRegion.free is invoked anywhere in this helper. -/
def retainRegions (result : Result) : IO Unit := do
  let mut bytes : Nat := 0
  for m in result.modules do
    unless m.data.constants.size ≤ result.rawOccurrences do
      throw <| IO.userError "Raw module lifetime/data consistency failed"
    bytes := bytes + m.region.size.toNat
  for m in result.externalModules do
    bytes := bytes + m.region.size.toNat
  IO.println s!"RAW_REGIONS_RETAINED {result.modules.size + result.externalModules.size} BYTES {bytes}"
end IndependentRawOLean
