import RawOLeanReconciliation
import RawOLeanClosure
import Lean.Util.CollectAxioms
open Lean
namespace Std3Containment

/-- Exact uncached declaration edges in Lean 4.35.0 CollectAxioms.collect. Sets
discard traversal multiplicity only; the accepted predicate is subset-of-Std3,
not the order or exact per-root array returned by that collector. -/
def officialEdges (ci : ConstantInfo) : NameSet := Id.run do
  let mut refs : NameSet := {}
  match ci with
  | .axiomInfo v => refs := v.type.getUsedConstantsAsSet
  | .defnInfo v => refs := v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .thmInfo v => refs := v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .opaqueInfo v => refs := v.type.getUsedConstantsAsSet ++ v.value.getUsedConstantsAsSet
  | .ctorInfo v => refs := v.type.getUsedConstantsAsSet
  | .recInfo v => refs := v.type.getUsedConstantsAsSet
  | .inductInfo v => refs := v.type.getUsedConstantsAsSet ++ NameSet.ofList v.ctors
  | .quotInfo _ => pure ()
  return refs

structure Result where
  names : NameSet
  officialEdgeChecks : Nat

/-- Complete actual-kernel fullStored closure, including existence, safety,
totality, Std3 and actual official-edge containment at EVERY visited CI. This
is the original stronger fullStored predicate, with an executable containment
certificate establishing the old per-root CollectAxioms subset predicate.
There is no elaborator lookup, ignored missing name, or original-env fallback. -/
def audit (env : Environment) (raw : Std.HashMap Name ConstantInfo) : IO Result := do
  unless env.header.trustLevel == 0 && !raw.isEmpty do
    throw <| IO.userError "Containment requires nonempty roots and trust zero"
  let kernel := env.toKernelEnv
  let mut todo : Array Name := #[]
  for (name, expected) in raw.toList do
    unless name == expected.name && !expected.isAxiom do
      throw <| IO.userError "Invalid RAW root key or axiom"
    let some actual := kernel.find? name | throw <| IO.userError s!"RAW absent: {name}"
    unless IndependentRawOLean.sameConstantInfo expected actual do
      throw <| IO.userError s!"RAW full CI mismatch: {name}"
    todo := todo.push name
  let mut seen : NameSet := {}
  let mut edges := 0
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := kernel.find? name | throw <| IO.userError s!"Stored dependency absent: {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe/partial CI: {name}"
    if ci.isAxiom && !#[`propext, `Classical.choice, `Quot.sound].contains name then
      throw <| IO.userError s!"Non-Std3 axiom: {name}"
    let stored := IndependentRawOLeanClosure.fullStoredDependencies ci
    for dep in (officialEdges ci).toList do
      unless stored.contains dep do
        throw <| IO.userError s!"Official edge missing from stored graph: {name}: {dep}"
      edges := edges + 1
    for dep in stored.toList do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"STD3_COMPLETE_STORED_VISITED {seen.toList.length}"
  IO.println s!"STD3_OFFICIAL_EDGE_CONTAINMENT_CHECKS {edges}"
  IO.println "STD3_FULL_STORED_IMPLIES_OFFICIAL_SUBSET3_PASS"
  return {
    names := seen
    officialEdgeChecks := edges
  }

/-- Actual reference control on every original serialized RAW root. It checks
the same conjoined Boolean predicate with the unmodified official collector. -/
def reference (env : Environment) (raw : Std.HashMap Name ConstantInfo) : IO Unit := do
  let ctx : Core.Context := {fileName := "OwnerPilotOfficialStd3Control", fileMap := FileMap.ofString ""}
  for (name, expected) in raw.toList do
    let some actual := env.toKernelEnv.find? name | throw <| IO.userError "Reference root absent"
    unless IndependentRawOLean.sameConstantInfo expected actual do
      throw <| IO.userError "Reference root full CI changed"
    let (axs, _) ← Core.CoreM.toIO (collectAxioms name) ctx {env := env}
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Official reference non-Std3 axiom: {name}: {ax}"
    IO.println s!"STD3_ACTUAL_OFFICIAL_REFERENCE_ROOT_PASS {name}"
  IO.println s!"STD3_ACTUAL_ALL_RAW_REFERENCE_ROOTS {raw.size}"
end Std3Containment
