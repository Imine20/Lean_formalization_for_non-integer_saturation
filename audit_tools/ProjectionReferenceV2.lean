import RawOLeanReconciliation
import RawOLeanClosure
import Lean
open Lean
namespace IndependentProjectionReferenceV2

/-- Explicit DAG traversal. Projection typeName is a declaration reference;
binder names, universe parameters and expression metadata keys are not. -/
def expressionReferences (root : Expr) : IO NameSet := do
  let mut todo : Array Expr := #[root]
  let mut seen : Std.HashSet ExprStructEq := {}
  let mut refs : NameSet := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    let key : ExprStructEq := ⟨e⟩
    if seen.contains key then continue
    seen := seen.insert key
    match e with
    | .const name _ => refs := refs.insert name
    | .proj typeName _ body =>
        refs := refs.insert typeName
        todo := todo.push body
    | .app f a => todo := (todo.push f).push a
    | .forallE _ domain body _ | .lam _ domain body _ =>
        todo := (todo.push domain).push body
    | .letE _ type value body _ => todo := ((todo.push type).push value).push body
    | .mdata _ body => todo := todo.push body
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => pure ()
  return refs

/-- V1 metadata edges are retained, with projection-aware traversal of every
stored type, definition/theorem/opaque value, and recursor-rule RHS. -/
def fullStoredDependencies (ci : ConstantInfo) : IO NameSet := do
  let mut refs ← expressionReferences ci.type
  if let some value := ci.value? true then
    refs := refs ++ (← expressionReferences value)
  match ci with
  | .defnInfo v => refs := refs ++ NameSet.ofList v.all
  | .thmInfo v => refs := refs ++ NameSet.ofList v.all
  | .opaqueInfo v => refs := refs ++ NameSet.ofList v.all
  | .inductInfo v => refs := refs ++ NameSet.ofList v.all ++ NameSet.ofList v.ctors
  | .ctorInfo v => refs := refs.insert v.induct
  | .recInfo v =>
      refs := refs ++ NameSet.ofList v.all
      for rule in v.rules do
        refs := refs.insert rule.ctor
        refs := refs ++ (← expressionReferences rule.rhs)
  | _ => pure ()
  for name in (IndependentRawOLeanClosure.fullStoredDependencies ci).toList do
    unless refs.contains name do
      throw <| IO.userError s!"V1 reference omitted from V2 for {ci.name}: {name}"
  return refs

structure ClosureResult where
  names : NameSet
  addedEdges : Array (Name × Name)

def allowedAxioms : Array Name := #[`propext,`Classical.choice,`Quot.sound]

/-- Reachability and safety on the genuine effective complete kernel records. -/
def closure (env : Environment) (roots : Std.HashMap Name ConstantInfo)
    (projectionAware : Bool) : IO ClosureResult := do
  unless env.header.trustLevel == 0 do throw <| IO.userError "Closure environment is not trust zero"
  if roots.isEmpty then throw <| IO.userError "Empty closure roots"
  let kernel := env.toKernelEnv
  let mut todo : Array Name := #[]
  for (name,ci) in roots.toList do
    unless name == ci.name do throw <| IO.userError "Root key/name mismatch"
    let some loaded := kernel.find? name | throw <| IO.userError s!"Root absent: {name}"
    unless IndependentRawOLean.sameConstantInfo ci loaded do
      throw <| IO.userError s!"Root complete CI differs literally: {name}"
    if ci.isAxiom then throw <| IO.userError s!"Mathematical/public root axiom: {name}"
    todo := todo.push name
  let mut seen : NameSet := {}
  let mut edges : Array (Name × Name) := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := kernel.find? name | throw <| IO.userError s!"Missing stored reference: {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe/partial reachable record: {name}"
    if ci.isAxiom && !allowedAxioms.contains name then
      throw <| IO.userError s!"Nonstandard genuine reachable axiom: {name}"
    let old := IndependentRawOLeanClosure.fullStoredDependencies ci
    let refs ← if projectionAware then fullStoredDependencies ci else pure old
    if projectionAware then
      for dep in refs.toList do
        if !old.contains dep then edges := edges.push (name,dep)
    for dep in refs.toList do
      if !seen.contains dep then todo := todo.push dep
  return ⟨seen,edges⟩

def sortedNames (names : NameSet) : Array String :=
  (names.toList.toArray.qsort (fun a b => a.quickCmp b == .lt)).map Name.toString

def saveNames (path : System.FilePath) (names : NameSet) : IO Unit := do
  let lines := sortedNames names
  let mut unique : Std.HashSet String := {}
  for line in lines do
    if unique.contains line then throw <| IO.userError "Name rendering is not injective"
    unique := unique.insert line
  IO.FS.writeFile path (String.intercalate "\n" lines.toList ++ "\n")

/-- Exact actual V1/V2 name-set comparison. No mathematical kernel replay occurs here. -/
def auditAndCompare (env : Environment) (roots : Std.HashMap Name ConstantInfo)
    (output : System.FilePath) : IO Unit := do
  let v1 ← closure env roots false
  let v2 ← closure env roots true
  let mut added : NameSet := {}
  for name in v1.names.toList do
    unless v2.names.contains name do throw <| IO.userError s!"V1 closure not contained in V2: {name}"
  for name in v2.names.toList do
    if !v1.names.contains name then added := added.insert name
  IO.FS.createDirAll output
  saveNames (output / "v1-names.txt") v1.names
  saveNames (output / "v2-names.txt") v2.names
  saveNames (output / "v2-minus-v1-names.txt") added
  let edges := v2.addedEdges.qsort fun a b =>
    a.1.quickCmp b.1 == .lt || (a.1 == b.1 && a.2.quickCmp b.2 == .lt)
  IO.FS.writeFile (output / "projection-added-edges.txt")
    (String.intercalate "\n" (edges.toList.map fun (a,b) => s!"{a}\t{b}") ++ "\n")
  IO.println s!"PROJECTION_V2_ROOTS {roots.size}"
  IO.println s!"PROJECTION_V1_CLOSURE_NAMES {v1.names.toList.length}"
  IO.println s!"PROJECTION_V2_CLOSURE_NAMES {v2.names.toList.length}"
  IO.println s!"PROJECTION_V2_MINUS_V1_NAMES {added.toList.length}"
  IO.println s!"PROJECTION_V2_ADDED_STORED_EDGES {v2.addedEdges.size}"
  IO.println "PROJECTION_V1_SUBSET_V2_EVERY_CI_PASS"
  IO.println "PROJECTION_V2_ALL_REACHABLE_PRESENT_SAFE_TOTAL_STANDARD3_PASS"
  IO.println "PROJECTION_V2_ACTUAL_INVENTORY_COMPARISON_PASS"
end IndependentProjectionReferenceV2