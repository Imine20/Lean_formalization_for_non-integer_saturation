import RawOLeanReconciliation
import ImportedRawReachableV2
open Lean
namespace SingleEnvironmentRaw

abbrev CIMap := Std.HashMap Name ConstantInfo

/-- Structural encoding preserves private/numeric Name components exactly. -/
def encodeName : Name → Json
  | .anonymous => Json.arr #[toJson "anonymous"]
  | .str parent value => Json.arr #[toJson "str", encodeName parent, toJson value]
  | .num parent value => Json.arr #[toJson "num", encodeName parent, toJson value]

partial def decodeName (value : Json) : Except String Name := do
  let entries ← value.getArr?
  match entries.toList with
  | [tag] =>
    unless (← tag.getStr?) == "anonymous" do throw "Invalid anonymous typed Name"
    return .anonymous
  | [tag, parent, payload] =>
    let parentName ← decodeName parent
    let tagText ← tag.getStr?
    if tagText == "str" then return .str parentName (← payload.getStr?)
    if tagText == "num" then return .num parentName (← fromJson? payload)
    throw "Invalid typed Name constructor"
  | _ => throw "Invalid typed Name arity"

def readName (value : Json) : IO Name := IO.ofExcept (decodeName value)

def readNames (value : Json) (key : String) : IO NameSet := do
  let values ← IO.ofExcept (value.getObjVal? key >>= Json.getArr?)
  let mut result : NameSet := {}
  for item in values do
    let name ← readName item
    if result.contains name then throw <| IO.userError "Duplicate structural typed Name"
    result := result.insert name
  return result

def encodedNames (names : NameSet) : Array Json :=
  (names.toList.toArray.map encodeName).qsort (fun a b => compare a.compress b.compress == .lt)

def namesEqual (left right : NameSet) : Bool :=
  left.toList.length == right.toList.length && left.toList.all right.contains

def rootNames (raw : CIMap) : NameSet := NameSet.ofList (raw.toList.map Prod.fst)

def typedCatalog (raw : IndependentRawOLean.Result) : Array Json := Id.run do
  let mut result : Array Json := #[]
  let mut seen : NameSet := {}
  for fm in raw.modules do
    for i in [:fm.data.constants.size] do
      let ci := fm.data.constants[i]!
      result := result.push (Json.mkObj [
        ("module", toJson fm.moduleName.toString), ("index", toJson i),
        ("typed_name", encodeName ci.name), ("name", toJson ci.name.toString),
        ("kind", toJson (IndependentRawOLean.kind ci)), ("duplicate", toJson (seen.contains ci.name))])
      seen := seen.insert ci.name
  return result

def ownerPairs (env : Environment) (raw : IndependentRawOLean.Result) : IO (Array Json) := do
  let mut result : Array Json := #[]
  for (name, _) in raw.raw.toList do
    let some owner := IndependentRawOLean.ownerName? env name |
      throw <| IO.userError "Reference RAW has no actual owner"
    result := result.push (Json.mkObj [("name", encodeName name), ("owner", encodeName owner)])
  return result.qsort (fun a b => compare a.compress b.compress == .lt)

def readOwners (reference : Json) : IO (Std.HashMap Name Name) := do
  let rows ← IO.ofExcept (reference.getObjVal? "typed_raw_owner_pairs" >>= Json.getArr?)
  let mut result : Std.HashMap Name Name := {}
  for row in rows do
    let name ← readName (← IO.ofExcept (row.getObjVal? "name"))
    let owner ← readName (← IO.ofExcept (row.getObjVal? "owner"))
    if result.contains name then throw <| IO.userError "Reference typed owner repeated"
    result := result.insert name owner
  return result

/-- Fresh independently retained RAW data; no original environment is imported.
The genuine original reference establishes actual ownership and the loaded/raw
literal equality. This adapter re-reads every exact frozen serialized occurrence
and preserves all table, duplicate, unsafe/partial, legacy and owner-copy checks.
All retained CIs and Name keys come from these independent RAW regions. -/
def decode (modules : Array Name) (expectedRoot : String) (reference : Json) : IO IndependentRawOLean.Result := do
  if modules.isEmpty then throw <| IO.userError "Empty independent RAW scope"
  let owners ← readOwners reference
  let expectedRaw ← readNames reference "typed_raw_names"
  let expectedOwned ← readNames reference "typed_owned_names"
  let root ← IO.FS.realPath expectedRoot
  let pathPrefix := IndependentRawOLean.normalizedPath root ++ "/"
  let mut listed : NameSet := {}
  let mut frozen : Array IndependentRawOLean.FrozenModule := #[]
  let mut raw : CIMap := {}
  let mut owned : CIMap := {}
  let mut occurrences := 0
  let mut duplicates := 0
  let mut extraNames := 0
  for mod in modules do
    if listed.contains mod then throw <| IO.userError "Duplicate independent RAW module"
    listed := listed.insert mod
    let file ← IO.FS.realPath (← findOLean mod)
    unless (IndependentRawOLean.normalizedPath file).startsWith pathPrefix do
      throw <| IO.userError "Independent RAW route outside exact selected root"
    for tier in [OLeanLevel.server, OLeanLevel.private] do
      if ← (tier.adjustFileName file).pathExists then
        throw <| IO.userError "Unexpected multipart PROJECT RAW"
    let (data, region) ← readModuleData file
    if data.isModule then throw <| IO.userError "Unexpected module-format PROJECT RAW"
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError "Independent RAW names/table lengths differ"
    let mut localNames : NameSet := {}
    for i in [:data.constants.size] do
      let ci := data.constants[i]!
      unless data.constNames[i]! == ci.name do throw <| IO.userError "Independent RAW key/name differs"
      if localNames.contains ci.name then throw <| IO.userError "Repeated RAW key within module"
      localNames := localNames.insert ci.name
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError "Independent RAW unsafe/partial"
      if ci.isAxiom then throw <| IO.userError "Independent RAW axiom"
      match ci with
      | .quotInfo _ => throw <| IO.userError "Independent RAW quotient"
      | _ => pure ()
      let some owner := owners[ci.name]? | throw <| IO.userError "RAW has no genuine reference owner"
      if let some prior := raw[ci.name]? then
        unless IndependentRawOLean.sameConstantInfo ci prior do
          throw <| IO.userError "Conflicting complete RAW duplicate"
        duplicates := duplicates + 1
      else
        raw := raw.insert ci.name ci
        if modules.contains owner then owned := owned.insert ci.name ci
      occurrences := occurrences + 1
    extraNames := extraNames + data.extraConstNames.size
    frozen := frozen.push { moduleName := mod, objectPath := file, data := data, region := region }
  unless namesEqual (rootNames raw) expectedRaw && namesEqual (rootNames owned) expectedOwned &&
      owners.size == raw.size do
    throw <| IO.userError "Independent RAW typed roots/actual-owned partition differs from genuine reference"
  let mut masked : Array Name := #[]
  let mut external : Array IndependentRawOLean.FrozenModule := #[]
  for (name, expected) in raw.toList do
    if owned.contains name then continue
    let some owner := owners[name]? | throw <| IO.userError "Masked owner absent"
    if modules.contains owner then throw <| IO.userError "Masked/owned partition contradiction"
    let file ← IO.FS.realPath (← findOLean owner)
    for tier in [OLeanLevel.server, OLeanLevel.private] do
      if ← (tier.adjustFileName file).pathExists then throw <| IO.userError "Masked owner has unsupported extra tier"
    let (data, region) ← readModuleData file
    unless !data.isModule && data.constNames.size == data.constants.size do
      throw <| IO.userError "Masked owner unsupported serialized table"
    let mut found : Option ConstantInfo := none
    for i in [:data.constants.size] do
      let ci := data.constants[i]!
      unless data.constNames[i]! == ci.name do throw <| IO.userError "Masked owner key/name differs"
      if ci.name == name then
        if found.isSome then throw <| IO.userError "Masked actual owner has duplicate target key"
        found := some ci
    let some actual := found | throw <| IO.userError "Masked name absent from actual owner serialization"
    unless IndependentRawOLean.sameConstantInfo expected actual do
      throw <| IO.userError "Masked RAW/actual-owner complete literal CI differs"
    external := external.push { moduleName := owner, objectPath := file, data := data, region := region }
    masked := masked.push name
  let result : IndependentRawOLean.Result := {
    modules := frozen
    externalModules := external
    raw := raw
    owned := owned
    rawOccurrences := occurrences
    duplicateOccurrences := duplicates
    maskedNames := masked
    extraMetadataNames := extraNames
  }
  let expectedOccurrences ← IO.ofExcept (reference.getObjValAs? Nat "raw_occurrences")
  let expectedDuplicates ← IO.ofExcept (reference.getObjValAs? Nat "duplicate_occurrences")
  let expectedCatalog ← IO.ofExcept (reference.getObjVal? "typed_occurrence_catalog")
  unless occurrences == expectedOccurrences && duplicates == expectedDuplicates &&
      Json.arr (typedCatalog result) == expectedCatalog do
    throw <| IO.userError "Complete independent serialized occurrence catalog differs"
  IndependentRawOLean.requireReplayInventory result result.raw
  return result

end SingleEnvironmentRaw
