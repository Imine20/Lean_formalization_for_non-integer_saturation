import Native435ScopeContract
import ImportedRawReachableV2
open Lean
namespace FullImportedBody

def expectedImports (row : Json) : IO (Name × Bool × Array Import) := do
  let name ← IO.ofExcept (row.getObjValAs? String "module")
  let isModule ← IO.ofExcept (row.getObjValAs? Bool "isModule")
  let imports ← IO.ofExcept ((row.getObjVal? "imports") >>= Json.getArr?)
  let mut result : Array Import := #[]
  for imp in imports do
    let mod ← IO.ofExcept (imp.getObjValAs? String "module")
    let importAll ← IO.ofExcept (imp.getObjValAs? Bool "importAll")
    let isExported ← IO.ofExcept (imp.getObjValAs? Bool "isExported")
    let isMeta ← IO.ofExcept (imp.getObjValAs? Bool "isMeta")
    let moduleName := (mod.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
    result := result.push { module := moduleName, importAll, isExported, isMeta }
  let moduleName := (name.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
  return (moduleName, isModule, result)

def checkSerializedHeaders (raw : IndependentRawOLean.Result) (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let data ← IO.ofExcept (Json.parse text >>= Json.getArr?)
  unless data.size == raw.modules.size do throw <| IO.userError "Selected raw header count differs"
  for i in [:data.size] do
    let (name, isModule, imports) ← expectedImports data[i]!
    let some frozen := raw.modules[i]? |
      throw <| IO.userError s!"Missing serialized module header at checked index {i}: {name}"
    unless frozen.moduleName == name && frozen.data.isModule == isModule && frozen.data.imports == imports do
      throw <| IO.userError s!"Actual serialized import flags/order differ from selected source: {name}"
    IO.println s!"ACTUAL_SELECTED_SERIALIZED_HEADER_EXACT {name}"
  IO.println s!"ACTUAL_SELECTED_SERIALIZED_HEADER_COUNT {raw.modules.size}"
  IO.println "ACTUAL_SELECTED_SERIALIZED_HEADERS_EXACT_PASS"

def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))
def nameArray (data : Json) (key : String) : IO (Array Name) := do
  let rows ← IO.ofExcept ((data.getObjVal? key) >>= Json.getArr?)
  let mut names : Array Name := #[]
  let mut seen : NameSet := {}
  for row in rows do
    let text ← IO.ofExcept row.getStr?
    let name := (text.splitOn ".").foldl (fun n s => Name.str n s) Name.anonymous
    if text.isEmpty || name.toString != text || seen.contains name then
      throw <| IO.userError s!"Invalid or repeated frozen name in {key}: {text}"
    seen := seen.insert name
    names := names.push name
  return names
def namesJson (names : Array Name) : Json := Json.arr (names.map fun n => toJson n.toString)

unsafe def run (root headers scopePath output : String) : IO Unit := do
  let headerText ← IO.FS.readFile headers
  let scopeText ← IO.FS.readFile scopePath
  let rows ← IO.ofExcept (Json.parse headerText >>= Json.getArr?)
  let scope ← IO.ofExcept (Json.parse scopeText)
  let modules ← nameArray scope "project_modules"
  let imports ← nameArray scope "imported_modules"
  let rawRows ← IO.ofExcept ((scope.getObjVal? "raw_names") >>= Json.getArr?)
  let mut expectedRaw : Std.HashSet String := {}
  for row in rawRows do
    let text ← IO.ofExcept row.getStr?
    if text.isEmpty || expectedRaw.contains text then throw <| IO.userError "Invalid or duplicate frozen RAW name text"
    expectedRaw := expectedRaw.insert text
  let frozen435 ← Native435ScopeContract.load
  let wantedProject ← Native435ScopeContract.moduleNames frozen435 "project_modules"
  let wantedImports ← Native435ScopeContract.moduleNames frozen435 "imported_modules"
  unless modules.size == wantedProject.size && modules.all wantedProject.contains &&
      imports.size == wantedImports.size && imports.all wantedImports.contains &&
      expectedRaw.size == (← Native435ScopeContract.expected frozen435 "raw_unique") do
    throw <| IO.userError "Frozen435 full primary scope differs"
  unless rows.size == modules.size do throw <| IO.userError "Header/scope module count differs"
  for i in [:rows.size] do
    let (name, _, _) ← expectedImports rows[i]!
    unless name == modules[i]! do throw <| IO.userError "Header/scope module order differs"
  let out : System.FilePath := output
  if ← out.pathExists then throw <| IO.userError "Output must be fresh"
  initSearchPath (← getBuildDir)
  let env ← importModules (modules.map fun name => {module := name}) {} 0 (loadExts := false)
  unless env.header.trustLevel == 0 do throw <| IO.userError "Original context trust is not zero"
  unless env.allImportedModuleNames.size == imports.size do throw <| IO.userError "Actual import count differs"
  let importedSet := NameSet.ofList imports.toList
  for name in env.allImportedModuleNames do
    unless importedSet.contains name do throw <| IO.userError s!"Unexpected actual import: {name}"
  let raw ← IndependentRawOLean.reconcile env modules root
  IndependentRawOLean.requireReplayInventory raw raw.raw
  checkSerializedHeaders raw headers
  unless raw.raw.size == expectedRaw.size do throw <| IO.userError "Actual RAW unique scope differs"
  let mut actualRawText : Std.HashSet String := {}
  for (name, _) in raw.raw.toList do
    let text := name.toString
    if !expectedRaw.contains text || actualRawText.contains text then
      throw <| IO.userError s!"Actual RAW name inventory differs or loses name identity: {text}"
    actualRawText := actualRawText.insert text
  let occurrences ← IO.ofExcept (scope.getObjValAs? Nat "expected_raw_occurrences")
  let duplicates ← IO.ofExcept (scope.getObjValAs? Nat "expected_raw_exact_duplicates")
  let externals ← IO.ofExcept (scope.getObjValAs? Nat "expected_external_unique_roots")
  unless raw.rawOccurrences == occurrences && raw.duplicateOccurrences == duplicates &&
      raw.maskedNames.size == externals && raw.raw.size == raw.owned.size + raw.maskedNames.size &&
      raw.rawOccurrences == raw.raw.size + raw.duplicateOccurrences do
    throw <| IO.userError "RAW occurrence/duplicate/actual-owner conservation differs"
  let result ← IndependentImportedRawReachableV2.audit env raw.raw
  IndependentImportedRawReachableV2.retainRegions result
  IndependentRawOLean.retainRegions raw
  unless result.modules == imports.size && result.scannedParts == (← IO.ofExcept (scope.getObjValAs? Nat "expected_complete_parts")) do
    throw <| IO.userError "Complete imported module/part coverage differs"
  unless (← IO.FS.readFile headers) == headerText && (← IO.FS.readFile scopePath) == scopeText do
    throw <| IO.userError "Scope inputs changed during audit"
  let mut occurrenceRows : Array Json := #[]
  for frozen in raw.modules do
    for ci in frozen.data.constants do
      let some owner := IndependentRawOLean.ownerName? env ci.name |
        throw <| IO.userError "Serialized occurrence lost actual ownership"
      occurrenceRows := occurrenceRows.push <| Json.mkObj [
        ("module", toJson frozen.moduleName.toString), ("name", toJson ci.name.toString),
        ("actual_owner", toJson owner.toString)]
  unless occurrenceRows.size == raw.rawOccurrences do throw <| IO.userError "Reported occurrence count differs"
  let report := Json.mkObj [
    ("schema", toJson "FULL772_PRIMARY_IMPORTED_BODY_COMPLETE_RESULT_V1"),
    ("primary_full772_imported_body_pass", toJson true),
    ("independent_owner_kernel_pass", toJson false), ("whole_acceptance", toJson false),
    ("other_owner_full_RAW_context_G6_included", toJson false),
    ("project_modules", namesJson modules), ("imported_modules", namesJson env.allImportedModuleNames),
    ("RAW_unique_names", namesJson (raw.raw.toList.map Prod.fst).toArray),
    ("RAW_occurrences", Json.arr occurrenceRows), ("RAW_occurrence_count", toJson raw.rawOccurrences),
    ("RAW_exact_duplicate_occurrences", toJson raw.duplicateOccurrences),
    ("RAW_owned_unique_count", toJson raw.owned.size), ("RAW_external_unique_names", namesJson raw.maskedNames),
    ("reachable_names", namesJson result.reachable.toList.toArray),
    ("complete_witness_names", namesJson result.witnesses.toList.toArray),
    ("complete_records_scanned", toJson result.completeRecordsScanned),
    ("reachable_complete_occurrences", toJson result.completeReachableOccurrences),
    ("identical_complete_duplicates", toJson result.identicalCompleteDuplicates),
    ("export_headers_matched", toJson result.exportedHeaders),
    ("lower_complete_copies_matched", toJson result.lowerCompleteCopies),
    ("scanned_parts", toJson result.scannedParts), ("scanned_region_bytes", toJson result.scannedBytes),
    ("peak_module_region_bytes", toJson result.peakModuleBytes), ("trust_level", toJson env.header.trustLevel.toNat)]
  IO.FS.writeFile out (report.compress ++ "\n")
  IO.println "FULL772_PRIMARY_IMPORTED_BODY_PASS"
end FullImportedBody

unsafe def main (args : List String) : IO UInt32 := do
  try
    let [root, headers, scopePath, output] := args | throw <| IO.userError "Expected root headers scope output"
    FullImportedBody.run root headers scopePath output
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"FULL772_PRIMARY_IMPORTED_BODY_FAIL {e}"
    return (1 : UInt32)
