import FractionalDimension.CSSPhysicalPresentations
import FractionalDimension.IndexedMinimum

set_option backward.isDefEq.respectTransparency false

/-! The intrinsic infimum over actual physical signed/mixed Pauli generating
families agrees exactly with the binary infimum, in every index universe. -/
namespace CSSHilbert
open FractionalDimension
noncomputable section
universe u

/-- A nonzero scalar Pauli as an actual invertible Hilbert-space operator. -/
def phasePauliUnit {n : ℕ} (c : ℂˣ) (a b : Bits n) : OperatorUnits n where
  val := c.val • P a b
  inv := c.inv • (pauliUnit a b).inv
  val_inv := by
    change (c.val • P a b).comp (c.inv • (pauliUnit a b).inv) = LinearMap.id
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, c.val_inv, one_smul]
    exact (pauliUnit a b).val_inv
  inv_val := by
    change (c.inv • (pauliUnit a b).inv).comp (c.val • P a b) = LinearMap.id
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, c.inv_val, one_smul]
    exact (pauliUnit a b).inv_val

@[simp] theorem phasePauliUnit_val {n : ℕ} (c : ℂˣ) (a b : Bits n) :
    (phasePauliUnit c a b).val = (c : ℂ) • P a b := rfl
@[simp] theorem phasePauliUnit_one {n : ℕ} (a b : Bits n) :
    phasePauliUnit 1 a b = pauliUnit a b := by
  apply Units.ext
  simp only [phasePauliUnit_val, Units.val_one, one_smul]
  rfl

theorem physicalOperatorGraph_pauli {n : ℕ} {ι : Type*} (g : ι → Pauli n) :
    physicalOperatorGraph (fun i => pauliUnit (g i).1 (g i).2) = indexedGeneratorGraph g := by
  ext q r
  change (q ≠ r ∧ ∃ i, operatorNonidentityAt (P (g i).1 (g i).2) q ∧
    operatorNonidentityAt (P (g i).1 (g i).2) r) ↔ _
  simp only [operator_support_exact]
  rfl

/-- Actual orthogonal CSS matrices at every block, without coding/geometric
conclusion fields. The associated binary and physical codes are definitions. -/
structure CSSMatrixFamily where
  n : ℕ → ℕ
  xChecks : ℕ → ℕ
  zChecks : ℕ → ℕ
  HX : (m : ℕ) → Matrix (Fin (xChecks m)) (Fin (n m)) F2
  HZ : (m : ℕ) → Matrix (Fin (zChecks m)) (Fin (n m)) F2
  orthogonal : ∀ m, HX m * (HZ m).transpose = 0

def CSSMatrixFamily.toStabilizerFamily (M : CSSMatrixFamily) : StabilizerFamily where
  n := M.n
  code m := CSSMatrices.toBinaryStabilizer (M.HX m) (M.HZ m) (M.orthogonal m)

/-- All connected actual physical Pauli generating lists for the same fixed
CSS groups. Index types may have arbitrary cardinality in any universe. -/
structure PhysicalPresentationFamily (M : CSSMatrixFamily) where
  index : ℕ → Type u
  generator : (m : ℕ) → index m → Pauli (M.n m)
  phase : (m : ℕ) → index m → ℂˣ
  generates : ∀ m, Subgroup.closure (Set.range (fun i =>
    phasePauliUnit (phase m i) (generator m i).1 (generator m i).2)) =
    actualStabilizer (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
      (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m))
  connected : ∀ m, (physicalOperatorGraph (fun i =>
    phasePauliUnit (phase m i) (generator m i).1 (generator m i).2)).Connected

namespace PhysicalPresentationFamily
variable {M : CSSMatrixFamily}

def operators (P : PhysicalPresentationFamily M) (m : ℕ) : P.index m → OperatorUnits (M.n m) :=
  fun i => phasePauliUnit (P.phase m i) (P.generator m i).1 (P.generator m i).2

def graphs (P : PhysicalPresentationFamily M) (m : ℕ) : SimpleGraph (Fin (M.n m)) :=
  physicalOperatorGraph (P.operators m)

theorem graphs_eq_binary (P : PhysicalPresentationFamily M) (m : ℕ) :
    P.graphs m = indexedGeneratorGraph (P.generator m) := by
  ext q r
  change (q ≠ r ∧ ∃ i, operatorNonidentityAt
    ((P.phase m i : ℂ) • CSSHilbert.P (P.generator m i).1 (P.generator m i).2) q ∧
    operatorNonidentityAt ((P.phase m i : ℂ) • CSSHilbert.P (P.generator m i).1 (P.generator m i).2) r) ↔ _
  exact physical_graph_eq (P.generator m) (fun i => (P.phase m i : ℂ))
    (fun i => Units.ne_zero (P.phase m i)) q r

/-- The binary span equation is proved from actual physical subgroup generation. -/
def toIndexed (P : PhysicalPresentationFamily M) : IndexedPresentationFamily.{u} M.toStabilizerFamily where
  index := P.index
  generator := P.generator
  span_eq m := physical_matrix_span (M.HX m) (M.HZ m) (M.orthogonal m) (P.generator m)
    (fun i => (P.phase m i : ℂ)) (fun i => Units.ne_zero (P.phase m i)) (P.operators m)
    (fun _ => rfl) (P.generates m)
  connected m := by
    rw [← P.graphs_eq_binary m]
    exact P.connected m

@[simp] theorem toIndexed_graphs_eq (P : PhysicalPresentationFamily M) :
    P.toIndexed.graphs = P.graphs := by
  funext m
  exact (P.graphs_eq_binary m).symm

/-- Every unrestricted binary indexed presentation has a genuine physical
canonical lift of the same fixed CSS group and the same graph. -/
def ofIndexed (Q : IndexedPresentationFamily.{u} M.toStabilizerFamily) : PhysicalPresentationFamily.{u} M where
  index := Q.index
  generator := Q.generator
  phase := fun _ _ => 1
  generates m := by
    simp only [phasePauliUnit_one]
    apply closure_mixed _ _ (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m))
    exact (Q.span_eq m).trans (CSSDistance.stabilizer_eq_prod_rowSpaces (M.HX m) (M.HZ m) (M.orthogonal m))
  connected m := by
    simp only [phasePauliUnit_one, physicalOperatorGraph_pauli]
    exact Q.connected m

@[simp] theorem ofIndexed_graphs_eq (Q : IndexedPresentationFamily.{u} M.toStabilizerFamily) :
    (ofIndexed Q).graphs = Q.graphs := by
  funext m
  exact (ofIndexed Q).graphs_eq_binary m
end PhysicalPresentationFamily

/-- The infimum includes every actual connected physical signed/mixed Pauli
family, with arbitrary and possibly infinitely redundant index types. -/
def minimumPhysicalIntrinsicDimension (M : CSSMatrixFamily) : EReal :=
  ⨅ P : PhysicalPresentationFamily.{u} M, AssouadDim M.n P.graphs

/-- Unconditional exact equality of the two domains' infima; no dimension,
cover, distance, locality or nonempty-domain hypothesis is used. -/
theorem minimumPhysicalIntrinsicDimension_eq_indexed (M : CSSMatrixFamily) :
    minimumPhysicalIntrinsicDimension.{u} M = minimumIndexedIntrinsicDimension.{u} M.toStabilizerFamily := by
  apply le_antisymm
  · apply le_iInf
    intro Q
    have h := iInf_le (fun P : PhysicalPresentationFamily.{u} M => AssouadDim M.n P.graphs)
      (PhysicalPresentationFamily.ofIndexed Q)
    simpa only [minimumPhysicalIntrinsicDimension, CSSMatrixFamily.toStabilizerFamily,
      PhysicalPresentationFamily.ofIndexed_graphs_eq] using h
  · apply le_iInf
    intro P
    have h := iInf_le (fun Q : IndexedPresentationFamily.{u} M.toStabilizerFamily =>
      AssouadDim M.n Q.graphs) P.toIndexed
    simpa only [minimumIndexedIntrinsicDimension, CSSMatrixFamily.toStabilizerFamily,
      PhysicalPresentationFamily.toIndexed_graphs_eq] using h

/-- Thus the genuine physical infimum equals the original complete finite-value
model, which retains every high-weight/nonlocal support edge. -/
theorem minimumPhysicalIntrinsicDimension_eq_finite (M : CSSMatrixFamily) :
    minimumPhysicalIntrinsicDimension.{u} M = minimumIntrinsicDimension M.toStabilizerFamily := by
  rw [minimumPhysicalIntrinsicDimension_eq_indexed, minimumIndexedIntrinsicDimension_eq_finite]

theorem all_physical_presentations_dimension_lower {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta)
    (P : PhysicalPresentationFamily.{u} M) : (beta : EReal) ≤ AssouadDim M.n P.graphs := by
  simpa only [CSSMatrixFamily.toStabilizerFamily,
    PhysicalPresentationFamily.toIndexed_graphs_eq] using
    all_indexed_presentations_dimension_lower construction P.toIndexed

/-- The requested beta0=beta equality for ALL actual physical connected
presentations. Concrete ConstructionInputs remain the actual coding input. -/
theorem minimumPhysicalIntrinsicDimension_eq {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta) :
    minimumPhysicalIntrinsicDimension.{u} M = (beta : EReal) := by
  rw [minimumPhysicalIntrinsicDimension_eq_finite]
  exact minimumIntrinsicDimension_eq_without_external_inputs construction

/-- A genuine physical minimizing family is constructed from the specified
binary presentation; attainment of an arbitrary infimum is never assumed. -/
theorem minimumPhysicalIntrinsicDimension_eq_and_attained {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta) :
    minimumPhysicalIntrinsicDimension.{u} M = (beta : EReal) ∧
      ∃ P : PhysicalPresentationFamily.{u} M, AssouadDim M.n P.graphs = (beta : EReal) := by
  refine ⟨minimumPhysicalIntrinsicDimension_eq construction, ?_⟩
  let Q := IndexedPresentationFamily.ofPresentationFamily.{u} construction.specified
  refine ⟨PhysicalPresentationFamily.ofIndexed Q, ?_⟩
  rw [PhysicalPresentationFamily.ofIndexed_graphs_eq, IndexedPresentationFamily.lifted_graphs_eq]
  exact specified_dimension_eq externalInputs_proved construction
end
end CSSHilbert