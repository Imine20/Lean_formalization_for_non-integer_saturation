import Lean
open Lean

namespace Native435ScopeContract

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def moduleNames (value : Json) (key : String) : IO (Array Name) := do
  let texts ← IO.ofExcept (value.getObjValAs? (Array String) key)
  let mut names : Array Name := #[]
  for text in texts do
    let name := (text.splitOn ".").foldl Name.str Name.anonymous
    if text.isEmpty || name.toString != text || names.contains name then
      throw <| IO.userError s!"Invalid/repeated frozen435 module: {key}: {text}"
    names := names.push name
  return names

def expected (value : Json) (key : String) : IO Nat :=
  IO.ofExcept (value.getObjVal? "expected" >>= fun row => row.getObjValAs? Nat key)

def requirePin (value : Json) (key : String) : IO Unit := do
  let pin ← IO.ofExcept (value.getObjValAs? String key)
  unless pin.length == 64 && pin.toList.all (fun c => "0123456789abcdef".contains c) do
    throw <| IO.userError s!"Missing exact frozen435 pin: {key}"

/-- This file is selected and hashed by the outer driver BEFORE/AFTER guards.
The JSON's freeze flags are data obligations, never proof/execution certificates.
The outer admission must qualify its independent native discovery wait and bytes. -/
def load : IO Json := do
  let some path ← IO.getEnv "AUDIT435_FROZEN_SCOPE_CONTRACT" |
    throw <| IO.userError "Set AUDIT435_FROZEN_SCOPE_CONTRACT to the independently frozen435 contract"
  let value ← readJson path
  unless (← IO.ofExcept (value.getObjValAs? String "schema")) ==
      "NATIVE435_FROZEN_STRONG_SCOPE_CONTRACT_V1" &&
      (← IO.ofExcept (value.getObjValAs? String "Lean_version")) == "4.35.0" &&
      (← IO.ofExcept (value.getObjValAs? Bool "frozen_for_acceptance")) do
    throw <| IO.userError "A discovery candidate is not a frozen435 acceptance contract"
  for field in #["source_manifest_sha256", "dependency_lock_sha256", "runtime_lean_sha256",
      "discovery_result_sha256", "discovery_actual_wait_sha256"] do
    requirePin value field
  let project ← moduleNames value "project_modules"
  let imported ← moduleNames value "imported_modules"
  unless project.size == 772 && !imported.isEmpty && project.all imported.contains &&
      (← expected value "project_modules") == project.size &&
      (← expected value "imported_modules") == imported.size do
    throw <| IO.userError "Frozen435 complete module scope disagrees"
  let unique ← expected value "raw_unique"
  let occurrences ← expected value "raw_occurrences"
  let duplicates ← expected value "exact_duplicates"
  unless unique != 0 && occurrences == unique + duplicates do
    throw <| IO.userError "Frozen435 RAW occurrence conservation disagrees"
  unless (← expected value "complete_parts") >= imported.size do
    throw <| IO.userError "Frozen435 complete part count is below module count"
  return value

def requireImportedManifest (manifest : Json) : IO Unit := do
  let scope ← load
  let wanted ← moduleNames scope "imported_modules"
  let rows ← IO.ofExcept (manifest.getObjVal? "modules" >>= Json.getArr?)
  let mut actual : Array Name := #[]
  for row in rows do
    let text ← IO.ofExcept (row.getObjValAs? String "module")
    let name := (text.splitOn ".").foldl Name.str Name.anonymous
    if text.isEmpty || name.toString != text || actual.contains name then
      throw <| IO.userError "Repeated/invalid435 W module"
    actual := actual.push name
  unless actual.size == wanted.size && actual.all wanted.contains &&
      (← IO.ofExcept (manifest.getObjValAs? Nat "module_count")) == wanted.size &&
      (← IO.ofExcept (manifest.getObjValAs? Nat "part_count")) ==
        (← expected scope "complete_parts") do
    throw <| IO.userError "435 W module set differs from independent frozen discovery"

def requireOwner (owner : Name) (count : Nat) : IO Unit := do
  let scope ← load
  let rows ← IO.ofExcept (scope.getObjVal? "public_owners" >>= Json.getArr?)
  let mut seen : Array Name := #[]
  let mut found := false
  for row in rows do
    let text ← IO.ofExcept (row.getObjValAs? String "module")
    let name := (text.splitOn ".").foldl Name.str Name.anonymous
    if text.isEmpty || name.toString != text || seen.contains name then
      throw <| IO.userError "Repeated/invalid frozen435 PUBLIC owner"
    seen := seen.push name
    if name == owner then
      unless (← IO.ofExcept (row.getObjValAs? Nat "raw_unique")) == count do
        throw <| IO.userError "435 owner RAW count differs from frozen discovery"
      found := true
  unless found do throw <| IO.userError "Unselected435 PUBLIC owner"

end Native435ScopeContract
