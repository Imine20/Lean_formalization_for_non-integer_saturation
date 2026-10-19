import OfficialReplayModuleBatches
import ReplayControlsAndAxioms753
import ProjectionReferenceV2
import ImportedRawReachableV2
import Std3Containment
import CanonicalCompleteWitness
import SingleEnvironmentRaw
open Lean
namespace PortableOwnerKernel


def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def nameOf (s : String) : Name :=
  (s.splitOn ".").foldl (fun n t => Name.str n t) Name.anonymous

/-- The established owner-contract: exact actual ordinary paths and COMPLETE
parts from the independently qualified current5761 probe, no PROJECT imports.
This is not a claim that absent Mathlib .lean files were source-header checked. -/
def qualify (env : Environment) (owner : Name) (publicRoot runtimeRoot probeFile indexFile : String) : IO Unit := do
  let probe ← readJson probeFile
  let ordinary ← IO.ofExcept (probe.getObjVal? "ordinary_paths")
  let parts ← IO.ofExcept (probe.getObjVal? "module_parts")
  let index ← readJson indexFile
  let projects ← IO.ofExcept (index.getObjValAs? (Array String) "topological_order")
  let publicPath ← IO.FS.realPath publicRoot
  let runtimePath ← IO.FS.realPath (System.FilePath.mk runtimeRoot / "lib/lean")
  let publicPrefix := publicPath.toString ++ "/"
  let runtimePrefix := runtimePath.toString ++ "/"
  for mod in env.allImportedModuleNames do
    if projects.contains mod.toString then throw <| IO.userError "PROJECT leaked into owner-only context"
    let expected ← IO.ofExcept (ordinary.getObjValAs? String mod.toString)
    let actual ← findOLean mod
    unless actual.toString == expected do throw <| IO.userError s!"Owner ordinary pin differs: {mod}"
    let actualPath ← IO.FS.realPath actual
    CanonicalCompleteWitness.qualifiedPart actualPath probe
    let expectedParts ← IO.ofExcept (parts.getObjValAs? (Array String) mod.toString)
    let actualParts ← IndependentImportedRawReachableV2.objectParts mod
    unless actualParts.map (fun p => p.toString) == expectedParts do
      throw <| IO.userError s!"Owner complete parts differ: {mod}"
    for part in actualParts do
      let actualPart ← IO.FS.realPath part
      CanonicalCompleteWitness.qualifiedPart actualPart probe
  let ownerPath ← IO.FS.realPath (← findOLean owner)
  unless ownerPath == publicPath / (owner.toString.replace "." "/" ++ ".olean") do
    throw <| IO.userError "Owner object is not its qualified canonical PUBLIC route"
  IO.println s!"OWNER_ACTUAL_QUALIFIED_IMPORTS {env.allImportedModuleNames.size}"

def inventory (env : Environment) (owner : Name) (expected : Nat) (publicRoot : String) : IO IndependentRawOLean.Result := do
  let raw ← IndependentRawOLean.reconcile env #[owner] publicRoot
  unless raw.modules.size == 1 && raw.raw.size == expected && raw.rawOccurrences == expected &&
      raw.duplicateOccurrences == 0 && raw.owned.size == expected && raw.maskedNames.isEmpty do
    throw <| IO.userError "Fresh owner inventory differs; recursive/external boundary needs explicit qualification"
  IndependentRawOLean.requireReplayInventory raw raw.raw
  return raw

def assertSame (original checked : Environment) (raw : Std.HashMap Name ConstantInfo) : IO Nat := do
  let a ← IndependentProjectionReferenceV2.closure original raw true
  let b ← IndependentProjectionReferenceV2.closure checked raw true
  unless a.names.toList.length == b.names.toList.length do
    throw <| IO.userError "Original/returned V2 closure size differs"
  for name in a.names.toList do
    unless b.names.contains name do throw <| IO.userError "Returned V2 closure omitted original name"
    let some x := original.toKernelEnv.find? name | throw <| IO.userError "Original V2 CI absent"
    let some y := checked.toKernelEnv.find? name | throw <| IO.userError "Returned V2 CI absent"
    unless IndependentRawOLean.sameConstantInfo x y do
      throw <| IO.userError s!"Reachable original/returned full CI differs: {name}"
  return a.names.toList.length

unsafe def run (phase ownerText expectedText publicRoot runtimeRoot probeFile indexFile priorFile manifestFile outputRoot : String) : IO Unit := do
  let owner := nameOf ownerText
  let some expected := expectedText.toNat? | throw <| IO.userError "Expected RAW count is not a natural"
  unless (owner == `Mathlib.Analysis.InnerProductSpace.Adjoint && expected == 223) ||
      (owner == `Mathlib.FieldTheory.Finite.Basic && expected == 138) ||
      (owner == `Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction && expected == 103) do
    throw <| IO.userError "Not one of the three fixed canonical owner scopes"
  let original ← importModules #[{module := owner}] {} 0 (loadExts := false)
  unless original.header.trustLevel == 0 do throw <| IO.userError "Owner trust differs from zero"
  qualify original owner publicRoot runtimeRoot probeFile indexFile
  let raw ← inventory original owner expected publicRoot
  let out := System.FilePath.mk outputRoot
  if phase == "reference" then
    let cert ← Std3Containment.audit original raw.raw
    Std3Containment.reference original raw.raw
    IndependentProjectionReferenceV2.auditAndCompare original raw.raw (out / "projection")
    let closure ← IndependentProjectionReferenceV2.closure original raw.raw true
    let manifest ← readJson manifestFile
    let witness ← CanonicalCompleteWitness.auditNames original closure.names manifest
    IO.FS.writeFile (out / "OWNER_REFERENCE_RESULT.json") ((Json.mkObj [
      ("module_order", toJson (#[owner.toString] : Array String)),
      ("typed_raw_names", Json.arr (SingleEnvironmentRaw.encodedNames (SingleEnvironmentRaw.rootNames raw.raw))),
      ("typed_owned_names", Json.arr (SingleEnvironmentRaw.encodedNames (SingleEnvironmentRaw.rootNames raw.owned))),
      ("typed_occurrence_catalog", Json.arr (SingleEnvironmentRaw.typedCatalog raw)),
      ("typed_V2_closure_names", Json.arr (SingleEnvironmentRaw.encodedNames closure.names)),
      ("typed_stored_closure_names", Json.arr (SingleEnvironmentRaw.encodedNames cert.names)),
      ("canonical_manifest_sha256", toJson (← IO.ofExcept (manifest.getObjValAs? String "manifest_identity"))),
      ("original_fullCI_safe_total_Std3_containment_V1V2", toJson true),
      ("original_to_all_required_global_complete_occurrences_literal_CI", toJson true),
      ("global_complete_witness_names", toJson witness.witnesses.toList.length),
      ("global_complete_witness_parts", toJson witness.scannedParts),
      ("owner", toJson owner.toString), ("raw_unique", toJson raw.raw.size),
      ("raw_occurrences", toJson raw.rawOccurrences), ("duplicate_occurrences", toJson raw.duplicateOccurrences),
      ("external_owned_raw", toJson raw.maskedNames.size),
      ("raw_names", toJson (IndependentProjectionReferenceV2.sortedNames (NameSet.ofList (raw.raw.toList.map Prod.fst)))),
      ("stored_closure_names", toJson cert.names.toList.length),
      ("official_edge_checks", toJson cert.officialEdgeChecks),
      ("actual_all_RAW_official_collectAxioms_control", toJson true),
      ("all_original_full_CI_Std3_safe_total_V1V2", toJson true),
      ("independent_owner_kernel_replay", toJson false),
      ("complete_imported_body_reaudit", toJson false),
      ("whole772_acceptance", toJson false)]).pretty ++ "\n")
    IO.println "OWNER_REFERENCE_FULLCI_STORED_STD3_V1V2_PASS"
  else if phase == "kernel" then
    let prior ← readJson priorFile
    unless (← IO.ofExcept (prior.getObjValAs? Bool "actual_all_RAW_official_collectAxioms_control")) &&
        (← IO.ofExcept (prior.getObjValAs? Bool "all_original_full_CI_Std3_safe_total_V1V2")) &&
        (← IO.ofExcept (prior.getObjValAs? String "owner")) == owner.toString &&
        (← IO.ofExcept (prior.getObjValAs? (Array String) "raw_names")) ==
          IndependentProjectionReferenceV2.sortedNames (NameSet.ofList (raw.raw.toList.map Prod.fst)) do
      throw <| IO.userError "Qualified independent reference scope differs"
    let some frozen := raw.modules[0]? | throw <| IO.userError "Owner frozen module absent"
    let base ← importModules frozen.data.imports {} 0 (loadExts := false)
    unless base.header.trustLevel == 0 do throw <| IO.userError "Base trust differs from zero"
    qualify base owner publicRoot runtimeRoot probeFile indexFile
    if base.allImportedModuleNames.contains owner then throw <| IO.userError "Owner module leaked into base"
    for (name, _) in raw.raw.toList do
      if (base.toKernelEnv.find? name).isSome then
        throw <| IO.userError s!"Owner RAW root already in base: {name}"
    IndependentReplayControlsAndAxioms753.kernelControls base
    let checked ← IndependentOfficialModuleReplay.replayModuleBatches #[owner] #[owner] raw raw.raw #[] base
    let cert ← Std3Containment.audit checked raw.raw
    IndependentProjectionReferenceV2.auditAndCompare checked raw.raw (out / "projection")
    let compared ← assertSame original checked raw.raw
    unless cert.names.toList.length == (← IO.ofExcept (prior.getObjValAs? Nat "stored_closure_names")) do
      throw <| IO.userError "Original/returned fullStored closure count differs"
    IO.FS.writeFile (out / "OWNER_KERNEL_RESULT.json") ((Json.mkObj [
      ("owner", toJson owner.toString), ("raw_unique", toJson raw.raw.size),
      ("raw_occurrences", toJson raw.rawOccurrences), ("duplicate_occurrences", toJson raw.duplicateOccurrences),
      ("external_owned_raw", toJson raw.maskedNames.size),
      ("raw_names", toJson (IndependentProjectionReferenceV2.sortedNames (NameSet.ofList (raw.raw.toList.map Prod.fst)))),
      ("stored_closure_names", toJson cert.names.toList.length),
      ("reachable_original_returned_full_CI_comparisons", toJson compared),
      ("official_edge_checks", toJson cert.officialEdgeChecks),
      ("actual_base_excludes_owner_and_all_RAW_roots", toJson true),
      ("official_kernel_all_RAW_replayed", toJson true),
      ("returned_full_CI_safe_total_Std3_V1V2", toJson true),
      ("positive_negative_and_literal_kernel_controls", toJson true),
      ("aliases", toJson (#[] : Array String)),
      ("complete_imported_body_reaudit", toJson false),
      ("whole772_acceptance", toJson false)]).pretty ++ "\n")
    IO.println "OWNER_ALL_RAW_RETURNED_KERNEL_FULLCI_STD3_V1V2_PASS"
  else if phase == "body" then
    let result ← IndependentImportedRawReachableV2.audit original raw.raw
    IndependentImportedRawReachableV2.retainRegions result
    IO.FS.writeFile (out / "OWNER_IMPORTED_BODY_RESULT.json") ((Json.mkObj [
      ("owner", toJson owner.toString), ("raw_unique", toJson raw.raw.size),
      ("raw_names", toJson (IndependentProjectionReferenceV2.sortedNames (SingleEnvironmentRaw.rootNames raw.raw))),
      ("reachable_names", toJson (IndependentProjectionReferenceV2.sortedNames result.reachable)),
      ("complete_witness_names", toJson (IndependentProjectionReferenceV2.sortedNames result.witnesses)),
      ("typed_reachable_names", Json.arr (SingleEnvironmentRaw.encodedNames result.reachable)),
      ("typed_complete_witness_names", Json.arr (SingleEnvironmentRaw.encodedNames result.witnesses)),
      ("imported_modules", toJson (original.allImportedModuleNames.map Name.toString)),
      ("complete_parts", toJson result.scannedParts), ("complete_modules", toJson result.modules),
      ("all_reachable_complete_literal_body_witnesses", toJson true),
      ("whole772_acceptance", toJson false)]).pretty ++ "\n")
    IO.println "OWNER_COMPLETE_IMPORTED_BODY_PASS"
  else throw <| IO.userError "Phase must be reference, kernel or body"
  IndependentRawOLean.retainRegions raw
end PortableOwnerKernel

unsafe def main (args : List String) : IO UInt32 := do
  try
    let [phase, owner, expected, publicRoot, runtimeRoot, probeFile, indexFile, priorFile, manifestFile, outputRoot] := args |
      throw <| IO.userError "Expected phase owner expected PUBLIC runtime probe index reference manifest output"
    initSearchPath (← getBuildDir)
    PortableOwnerKernel.run phase owner expected publicRoot runtimeRoot probeFile indexFile priorFile manifestFile outputRoot
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"OWNER_KERNEL_PILOT_FAIL {e}"
    return (1 : UInt32)
