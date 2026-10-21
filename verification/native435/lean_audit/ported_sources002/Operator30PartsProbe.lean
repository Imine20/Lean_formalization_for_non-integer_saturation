import ImportedRawReachableV2
open Lean
namespace Operator30PartsProbe

def run (headers manifest : String) : IO Unit := do
  let headerText ← IO.FS.readFile headers
  let rows ← IO.ofExcept (Json.parse headerText >>= Json.getArr?)
  let manifestText ← IO.FS.readFile manifest
  let data ← IO.ofExcept (Json.parse manifestText)
  let records ← IO.ofExcept ((data.getObjVal? "source_records") >>= Json.getArr?)
  let mut projectUniverse : NameSet := {}
  for row in records do
    let text ← IO.ofExcept (row.getObjValAs? String "module")
    let name := (text.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
    if text.isEmpty || name.toString != text || projectUniverse.contains name then
      throw <| IO.userError "Invalid complete PROJECT manifest"
    projectUniverse := projectUniverse.insert name
  let mut modules : Array Name := #[]
  for row in rows do
    let text ← IO.ofExcept (row.getObjValAs? String "module")
    let name := (text.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous
    if text.isEmpty || name.toString != text || modules.contains name || !projectUniverse.contains name then
      throw <| IO.userError "Invalid selected header module"
    modules := modules.push name
  if modules.isEmpty then throw <| IO.userError "Empty selected scope"
  initSearchPath (← getBuildDir)
  let original ← importModules (modules.map fun name => {module := name}) {} 0 (loadExts := false)
  unless original.header.trustLevel == 0 do throw <| IO.userError "Probe trust differs from zero"
  for name in original.allImportedModuleNames do
    if projectUniverse.contains name && !modules.contains name then
      throw <| IO.userError s!"Selected PROJECT set not closed: {name}"
  for name in original.allImportedModuleNames do
    IO.println s!"ACTUAL_MODULE_BASE {name} {← findOLean name}"
    for path in (← IndependentImportedRawReachableV2.objectParts name) do
      IO.println s!"ACTUAL_MODULE_PART {name} {path}"
  unless (← IO.FS.readFile headers) == headerText && (← IO.FS.readFile manifest) == manifestText do
    throw <| IO.userError "Probe scope metadata changed"
  IO.println "ACTUAL_OBJECT_PART_PROBE_PASS"
end Operator30PartsProbe

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [headers,manifest] => Operator30PartsProbe.run headers manifest; return (0 : UInt32)
    | _ => return (2 : UInt32)
  catch e => IO.eprintln s!"OPERATOR30_PARTS_PROBE_FAIL {e}"; return (1 : UInt32)
