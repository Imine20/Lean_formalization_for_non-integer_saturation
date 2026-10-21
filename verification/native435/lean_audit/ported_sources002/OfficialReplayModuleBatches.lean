import Lean
import Lean.Replay
import RawOLeanReconciliation
open Lean
namespace IndependentOfficialModuleReplay
def replayModuleBatches (projectModules replayModuleOrder : Array Name) (raw : IndependentRawOLean.Result)
    (replaySet : Std.HashMap Name ConstantInfo) (aliases : Array (Name × Name))
    (base : Environment) : IO Environment := do
  unless replayModuleOrder.size == projectModules.size &&
      replayModuleOrder.all (projectModules.contains ·) do
    throw <| IO.userError "Module replay order differs from exact project set"
  let mut seenModules : NameSet := {}
  let mut submitted : Std.HashMap Name ConstantInfo := {}
  let mut checked := base
  let mut duplicateOccurrences := 0
  let mut batches := 0
  let mut retentionChecks := 0
  for moduleName in replayModuleOrder do
    if seenModules.contains moduleName then throw <| IO.userError "Repeated module in replay order"
    seenModules := seenModules.insert moduleName
    let some frozen := raw.modules.find? (fun r => r.moduleName == moduleName) |
      throw <| IO.userError s!"Raw module absent from replay order: {moduleName}"
    for dep in frozen.data.imports do
      if projectModules.contains dep.module && !seenModules.contains dep.module then
        throw <| IO.userError s!"Replay module dependency not yet checked: {moduleName}: {dep.module}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for sourceCI in frozen.data.constants do
      unless IndependentRawOLean.sameConstantInfo raw.raw[sourceCI.name]! sourceCI do
        throw <| IO.userError "Raw source occurrence changed before batch submission"
      let name := match aliases.find? (fun p => p.1 == sourceCI.name) with
        | some pair => pair.2
        | none => sourceCI.name
      let some ci := replaySet[name]? | throw <| IO.userError "Raw declaration absent from exact replay set"
      if let some prior := submitted[name]? then
        unless IndependentRawOLean.sameConstantInfo prior ci do
          throw <| IO.userError "Previously checked duplicate occurrence differs"
        duplicateOccurrences := duplicateOccurrences+1
      else
        batch := batch.insert name ci
        submitted := submitted.insert name ci
    let priorKernel := checked.toKernelEnv
    checked := Environment.ofKernelEnv priorKernel
    unless checked.header.trustLevel == 0 do throw <| IO.userError "Checkpoint trust level differs from zero"
    for (name,expected) in submitted.toList do
      if !batch.contains name then
        let some beforeCI := priorKernel.find? name | throw <| IO.userError "Previously submitted CI missing before checkpoint"
        let some afterCI := checked.toKernelEnv.find? name | throw <| IO.userError "Previously submitted CI missing after checkpoint"
        unless IndependentRawOLean.sameConstantInfo expected beforeCI &&
            IndependentRawOLean.sameConstantInfo beforeCI afterCI do
          throw <| IO.userError s!"Checkpoint changed a previously checked literal CI: {name}"
        retentionChecks := retentionChecks+1
    for (name,_) in batch.toList do
      if (checked.toKernelEnv.find? name).isSome then
        throw <| IO.userError s!"Batch declaration already present before official replay: {name}"
    let nextKernel ← checked.toKernelEnv.replay batch
    checked := Environment.ofKernelEnv nextKernel
    for (name,ci) in batch.toList do
      let some finalCI := checked.toKernelEnv.find? name | throw <| IO.userError "Batch declaration missing after replay"
      unless IndependentRawOLean.sameConstantInfo ci finalCI do
        throw <| IO.userError s!"Batch literal record changed: {name}"
    batches := batches+1
    IO.println s!"OFFICIAL_REPLAY_MODULE_BATCH_PASS {moduleName} {batch.size}"
  unless submitted.size == replaySet.size && duplicateOccurrences == raw.duplicateOccurrences do
    throw <| IO.userError "Batch replay omitted a unique declaration or miscounted duplicate occurrences"
  for (name,ci) in replaySet.toList do
    let some submittedCI := submitted[name]? | throw <| IO.userError "Unique declaration not submitted"
    unless IndependentRawOLean.sameConstantInfo ci submittedCI do
      throw <| IO.userError "Submitted declaration differs from exact raw replay input"
  IO.println s!"OFFICIAL_REPLAY_CHECKPOINT_LITERAL_RETENTION_CHECKS {retentionChecks}"
  IO.println s!"OFFICIAL_REPLAY_BATCHES {batches}"
  IO.println s!"OFFICIAL_REPLAY_BATCH_UNIQUE_DECLARATIONS {submitted.size}"
  IO.println s!"OFFICIAL_REPLAY_BATCH_IDENTICAL_DUPLICATE_OCCURRENCES {duplicateOccurrences}"
  return checked

end IndependentOfficialModuleReplay
