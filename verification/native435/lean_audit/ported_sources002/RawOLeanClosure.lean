import RawOLeanReconciliation
import Lean.Util.FoldConsts
open Lean
namespace IndependentRawOLeanClosure

/-- Every kernel-expression dependency and every declaration-name cross-reference
stored in ConstantInfo. Universe parameter names and the constant's own key are
not references to declarations. Recursor RHS, constructors, opaque values and
all mutual-block members are explicitly included. -/
def fullStoredDependencies (ci : ConstantInfo) : NameSet := Id.run do
  let mut refs := ci.type.getUsedConstantsAsSet
  if let some value := ci.value? true then
    refs := refs ++ value.getUsedConstantsAsSet
  match ci with
  | .defnInfo v => refs := refs ++ NameSet.ofList v.all
  | .thmInfo v => refs := refs ++ NameSet.ofList v.all
  | .opaqueInfo v => refs := refs ++ NameSet.ofList v.all
  | .inductInfo v =>
      refs := refs ++ NameSet.ofList v.all ++ NameSet.ofList v.ctors
  | .ctorInfo v => refs := refs.insert v.induct
  | .recInfo v =>
      refs := refs ++ NameSet.ofList v.all
      for rule in v.rules do
        refs := refs.insert rule.ctor
        refs := refs ++ rule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return refs

structure Result where
  roots : Nat
  constants : Nat
  standardAxioms : Array Name

def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Traverse one visited closure rooted at the ACTUAL raw project union. Raw roots
must equal loaded CI literally and may not be axioms. Reject all reachable unsafe,
partial or missing constants and every axiom outside the standard three. -/
def auditClosure (env : Environment) (raw : Std.HashMap Name ConstantInfo) : IO Result := do
  if raw.isEmpty then throw <| IO.userError "Empty raw closure root map"
  let mut todo : Array Name := #[]
  for (name, ci) in raw.toList do
    unless name == ci.name do
      throw <| IO.userError s!"Raw closure root key/name disagreement: {name}"
    let some loaded := env.toKernelEnv.find? name |
      throw <| IO.userError s!"Raw closure root absent from environment: {name}"
    unless IndependentRawOLean.sameConstantInfo ci loaded do
      throw <| IO.userError s!"Raw closure root differs from loaded full ConstantInfo: {name}"
    match ci with
    | .axiomInfo _ => throw <| IO.userError s!"Raw closure project axiom: {name}"
    | _ => pure ()
    todo := todo.push name
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.toKernelEnv.find? name |
      throw <| IO.userError s!"Missing full-stored closure constant: {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe/partial full-stored closure constant: {name}"
    if let .axiomInfo _ := ci then
      unless allowedAxioms.contains name do
        throw <| IO.userError s!"Forbidden full-stored closure axiom: {name}"
      axioms := axioms.insert name
    for dep in (fullStoredDependencies ci).toList do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"RAW_CLOSURE_ROOTS {raw.size}"
  IO.println s!"RAW_FULL_STORED_CLOSURE_CONSTANTS {seen.toList.length}"
  IO.println s!"RAW_FULL_STORED_STANDARD_AXIOMS {axioms.toList}"
  IO.println "RAW_FULL_STORED_CLOSURE_PASS"
  return { roots := raw.size, constants := seen.toList.length, standardAxioms := axioms.toList.toArray }
end IndependentRawOLeanClosure
