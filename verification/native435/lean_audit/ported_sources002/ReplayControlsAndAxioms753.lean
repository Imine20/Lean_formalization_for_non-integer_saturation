import Lean
import Lean.Replay
import Lean.Util.CollectAxioms
import RawOLeanReconciliation
open Lean
namespace IndependentReplayControlsAndAxioms753

/-- Genuine official positive/negative controls in discarded environments.
The original project-free base is returned neither changed nor extended. -/
def kernelControls (base : Environment) : IO Unit := do
  unless base.header.trustLevel == 0 do
    throw <| IO.userError "Kernel control base is not trust zero"
  -- Actual collectAxioms smoke controls: singleton proper subsets and empty set.
  -- These use the clean base and create no declarations or retained environment.
  let smokeCtx : Core.Context := {fileName:="IndependentStrong753Std3Smoke",fileMap:=FileMap.ofString ""}
  for name in #[`propext,`Classical.choice,`Quot.sound] do
    let (axs, _) ← Core.CoreM.toIO (collectAxioms name) smokeCtx {env:=base}
    unless axs.toList == [name] do
      throw <| IO.userError s!"Standard axiom singleton smoke failed {name}: {axs.toList}"
    IO.println s!"STD3_SMOKE_CONTROL {name} {axs.toList}"
  let (emptyAxs, _) ← Core.CoreM.toIO (collectAxioms `True.intro) smokeCtx {env:=base}
  unless emptyAxs.toList.isEmpty do
    throw <| IO.userError s!"Empty standard axiom smoke failed: {emptyAxs.toList}"
  IO.println s!"STD3_SMOKE_CONTROL True.intro {emptyAxs.toList}"
  IO.println "STANDARD_AXIOM_PROPER_SUBSET_AND_EMPTY_SMOKE_CONTROLS_PASS"
  let trueName := `IndependentStrong753UnitControls.validTrue
  let falseName := `IndependentStrong753UnitControls.invalidFalse
  if (base.find? trueName).isSome || (base.find? falseName).isSome then
    throw <| IO.userError "Nonfresh control names"
  let valid : TheoremVal := { name := trueName, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro, all := [trueName] }
  let control ← base.toKernelEnv.replay (({} : Std.HashMap Name ConstantInfo).insert trueName (.thmInfo valid))
  unless (control.find? trueName).any (IndependentRawOLean.sameConstantInfo (.thmInfo valid)) do
    throw <| IO.userError "Positive control full CI mismatch"
  IO.println "POSITIVE_TRUE_KERNEL_CONTROL_PASS"
  let invalid : TheoremVal := {valid with name:=falseName,type:=mkConst ``False,all:=[falseName]}
  let mut rejected := false
  try
    let _ ← base.toKernelEnv.replay (({} : Std.HashMap Name ConstantInfo).insert falseName (.thmInfo invalid))
  catch _ => rejected := true
  unless rejected do throw <| IO.userError "Invalid False was accepted"
  IO.println "NEGATIVE_FALSE_KERNEL_REJECTION_PASS"
  let a := Expr.lam `a (mkConst ``True) (.bvar 0) .default
  let b := Expr.lam `b (mkConst ``True) (.bvar 0) .implicit
  unless a == b && !(Expr.equal a b) do throw <| IO.userError "Literal AST control failed"
  IO.println "LITERAL_AST_BINDER_NEGATIVE_CONTROL_PASS"
  unless (base.find? trueName).isNone && (base.find? falseName).isNone do
    throw <| IO.userError "Control environment contaminated clean base"
  IO.println "DISCARDED_CONTROL_ENVIRONMENTS_CLEAN_BASE_PASS"

/-- Independent collectAxioms traversal in the ACTUAL Environment returned by
trust-zero official replay. Every raw key, including generated/private records,
gets one report; this count is never inferred from the 444 source requests. -/
def auditReplayedAxioms (checked : Environment)
    (raw : Std.HashMap Name ConstantInfo) : IO Unit := do
  unless checked.header.trustLevel == 0 do
    throw <| IO.userError "Replayed axiom environment is not trust zero"
  if raw.isEmpty then throw <| IO.userError "Empty actual replayed raw root set"
  let ctx : Core.Context := {fileName:="IndependentStrong753ReplayedAxioms",fileMap:=FileMap.ofString ""}
  for (name, ci) in raw.toList do
    let some actual := checked.toKernelEnv.find? name |
      throw <| IO.userError s!"Actual replayed axiom root missing {name}"
    unless IndependentRawOLean.sameConstantInfo ci actual do
      throw <| IO.userError s!"Actual replayed axiom root full CI differs {name}"
    if actual.isAxiom || actual.isUnsafe || actual.isPartial then
      throw <| IO.userError s!"Unsafe/partial/axiom actual replayed root {name}"
    let (axioms, _) ← Core.CoreM.toIO (collectAxioms name) ctx {env:=checked}
    for ax in axioms do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throw <| IO.userError s!"Nonstandard ACTUALLY REPLAYED axiom {name}: {ax}"
    IO.println s!"ACTUALLY_REPLAYED_AXIOMS {name} {axioms.toList}"
  IO.println s!"ACTUALLY_REPLAYED_RAW_STD3_DECLARATIONS {raw.size}"
  IO.println "ACTUALLY_REPLAYED_ALL_RAW_STANDARD3_PASS"
end IndependentReplayControlsAndAxioms753
