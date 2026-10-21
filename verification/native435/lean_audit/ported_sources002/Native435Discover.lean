import SingleEnvironmentRaw
import CanonicalCompleteWitness
open Lean

namespace Native435Discover

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def importJson (imp : Lean.Import) : Json := Json.mkObj [
  ("module", toJson imp.module.toString), ("importAll", toJson imp.importAll),
  ("isExported", toJson imp.isExported), ("isMeta", toJson imp.isMeta)]

def partJson (part : ModuleData × CompactedRegion) : Json := Json.mkObj [
  ("is_module", toJson part.1.isModule),
  ("imports", Json.arr (part.1.imports.map importJson)),
  ("complete_or_lower_constant_count", toJson part.1.constants.size),
  ("extra_metadata_names", toJson part.1.extraConstNames.size)]

def sourceModules (manifest : Json) : IO (Array Name) := do
  let texts ← IO.ofExcept (manifest.getObjValAs? (Array String) "topological_order")
  let records ← IO.ofExcept (manifest.getObjVal? "source_records" >>= Json.getArr?)
  let mut names : Array Name := #[]
  for text in texts do
    let name := (text.splitOn ".").foldl Name.str Name.anonymous
    if text.isEmpty || name.toString != text || names.contains name then
      throw <| IO.userError "Invalid/repeated native435 PROJECT module"
    names := names.push name
  unless names.size == 772 && records.size == names.size do
    throw <| IO.userError "Discovery requires the complete exact772 source manifest"
  let mut recordNames : NameSet := {}
  for row in records do
    let text ← IO.ofExcept (row.getObjValAs? String "module")
    let name := (text.splitOn ".").foldl Name.str Name.anonymous
    unless names.contains name && !recordNames.contains name do
      throw <| IO.userError "435 source records and module order disagree"
    recordNames := recordNames.insert name
  return names

def run (phase manifestText moduleText rootText outputText : String) : IO Unit := do
  let output : System.FilePath := outputText
  if ← output.pathExists then throw <| IO.userError "Discovery output must be fresh"
  let manifest ← readJson manifestText
  let project ← sourceModules manifest
  let modules ← if phase == "project" then pure project else do
    unless phase == "owner" do throw <| IO.userError "Discovery phase must be project or owner"
    let name := (moduleText.splitOn ".").foldl Name.str Name.anonymous
    unless !moduleText.isEmpty && name.toString == moduleText && !project.contains name do
      throw <| IO.userError "Invalid external owner discovery module"
    pure #[name]
  initSearchPath (← getBuildDir)
  let original ← importModules (modules.map fun module => {module}) {} 0 (loadExts := false)
  unless original.header.trustLevel == 0 do throw <| IO.userError "Discovery trust is not zero"
  let raw ← IndependentRawOLean.reconcile original modules rootText
  IndependentRawOLean.requireReplayInventory raw raw.raw
  let mut moduleRows : Array Json := #[]
  let mut zeroRaw : Array String := #[]
  for frozen in raw.modules do
    if frozen.data.constants.isEmpty then zeroRaw := zeroRaw.push frozen.moduleName.toString
    moduleRows := moduleRows.push <| Json.mkObj [
      ("module", toJson frozen.moduleName.toString),
      ("ordinary", toJson frozen.objectPath.toString),
      ("parts", toJson (frozen.paths.map System.FilePath.toString)),
      ("serialized_parts", Json.arr (frozen.parts.map partJson)),
      ("imports", Json.arr (frozen.data.imports.map importJson)),
      ("isModule", toJson frozen.data.isModule),
      ("complete_raw_count", toJson frozen.data.constants.size)]
  let mut imports : Array Json := #[]
  for moduleName in original.allImportedModuleNames do
    let paths ← CanonicalCompleteWitness.objectParts moduleName
    let some ordinary := paths[0]? | throw <| IO.userError "Discovery import has no ordinary part"
    imports := imports.push <| Json.mkObj [
      ("module", toJson moduleName.toString), ("ordinary", toJson ordinary.toString),
      ("parts", toJson (paths.map System.FilePath.toString))]
  let ownerPairs ← SingleEnvironmentRaw.ownerPairs original raw
  let result := Json.mkObj [
    ("schema", toJson "NATIVE435_INVENTORY_DISCOVERY_V1"),
    ("Lean_version", toJson "4.35.0"), ("phase", toJson phase),
    ("frozen_for_acceptance", toJson false), ("mathematical_acceptance_claimed", toJson false),
    ("source_manifest", toJson manifestText), ("actual_root", toJson rootText),
    ("trust_level", toJson original.header.trustLevel.toNat),
    ("module_order", toJson (modules.map Name.toString)),
    ("module_count", toJson modules.size), ("module_headers", Json.arr moduleRows),
    ("zero_RAW_modules", toJson zeroRaw),
    ("imported_modules", toJson (original.allImportedModuleNames.map Name.toString)),
    ("imported_module_parts", Json.arr imports),
    ("raw_unique", toJson raw.raw.size), ("raw_occurrences", toJson raw.rawOccurrences),
    ("exact_duplicates", toJson raw.duplicateOccurrences),
    ("actual_context_owned", toJson raw.owned.size),
    ("typed_raw_names", toJson (SingleEnvironmentRaw.encodedNames (SingleEnvironmentRaw.rootNames raw.raw))),
    ("typed_owned_names", toJson (SingleEnvironmentRaw.encodedNames (SingleEnvironmentRaw.rootNames raw.owned))),
    ("typed_raw_owner_pairs", Json.arr ownerPairs),
    ("typed_occurrence_catalog", Json.arr (SingleEnvironmentRaw.typedCatalog raw)),
    ("all_complete_RAW_CI_equal_actual_kernel", toJson true),
    ("new_kernel_replay_or_Std3_or_imported_body_PASS_claimed", toJson false)]
  IndependentRawOLean.retainRegions raw
  IO.FS.writeFile output (result.pretty ++ "\n")
  IO.println "NATIVE435_INVENTORY_DISCOVERY_COMPLETE_NOT_ACCEPTANCE"

end Native435Discover

def main (args : List String) : IO UInt32 := do
  try
    let [phase, manifest, moduleName, root, output] := args |
      throw <| IO.userError "Expected project|owner source-manifest.json owner-or-unused root fresh-output.json"
    Native435Discover.run phase manifest moduleName root output
    return (0 : UInt32)
  catch error =>
    IO.eprintln s!"NATIVE435_DISCOVERY_HOLD {error}"
    return (1 : UInt32)
