import FractionalDimension.PhysicalMinimum

/-! The intrinsic infimum over all ACTUAL operator generating presentations.
Pauli coordinates/phases are derived from true subgroup generation, not inputs. -/
namespace CSSHilbert
open FractionalDimension
noncomputable section
universe u

/-- No binary coordinates, phases, span or locality certificate is supplied. -/
structure OperatorPresentationFamily (M : CSSMatrixFamily) where
  index : ℕ → Type u
  row : (m : ℕ) → index m → OperatorUnits (M.n m)
  generates : ∀ m, Subgroup.closure (Set.range (row m)) =
    actualStabilizer (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
      (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m))
  connected : ∀ m, (physicalOperatorGraph (row m)).Connected

namespace OperatorPresentationFamily
variable {M : CSSMatrixFamily}

def graphs (Q : OperatorPresentationFamily M) (m : ℕ) : SimpleGraph (Fin (M.n m)) :=
  physicalOperatorGraph (Q.row m)

/-- Every named actual operator belongs to the same fixed physical subgroup. -/
theorem row_mem (Q : OperatorPresentationFamily M) (m : ℕ) (i : Q.index m) :
    Q.row m i ∈ actualStabilizer (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
      (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) := by
  rw [← Q.generates m]
  exact Subgroup.subset_closure ⟨i,rfl⟩

/-- Unitarity is a consequence of genuine subgroup generation, not a premise. -/
theorem row_inner (Q : OperatorPresentationFamily M) (m : ℕ) (i : Q.index m)
    (f g : Hilbert (M.n m)) : inner ℂ ((Q.row m i).val f) ((Q.row m i).val g) = inner ℂ f g :=
  actualStabilizer_unitary _ _ (matrix_orthogonality _ _ (M.orthogonal m)) _ (Q.row_mem m i) f g

theorem row_representation (Q : OperatorPresentationFamily M) (m : ℕ) (i : Q.index m) :
    ∃ p : Pauli (M.n m), Q.row m i = pauliUnit p.1 p.2 := by
  obtain ⟨a,ha,b,hb,he⟩ := Q.row_mem m i
  exact ⟨(a,b),he⟩

/-- Canonical coordinates are chosen only after actual subgroup membership. -/
def bits (Q : OperatorPresentationFamily M) (m : ℕ) (i : Q.index m) : Pauli (M.n m) :=
  Classical.choose (Q.row_representation m i)

theorem row_eq (Q : OperatorPresentationFamily M) (m : ℕ) (i : Q.index m) :
    Q.row m i = pauliUnit (Q.bits m i).1 (Q.bits m i).2 :=
  Classical.choose_spec (Q.row_representation m i)

/-- The WHOLE binary Pauli value set of the actual rows is retained exactly.
Faithfulness removes any possible dependence on the coordinate choice. -/
theorem bits_range_iff (Q : OperatorPresentationFamily M) (m : ℕ) (p : Pauli (M.n m)) :
    p ∈ Set.range (Q.bits m) ↔ ∃ i, Q.row m i = pauliUnit p.1 p.2 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,Q.row_eq m i⟩
  · rintro ⟨i,hi⟩
    have he := (Q.row_eq m i).symm.trans hi
    have hp := P_injective (Q.bits m i).1 (Q.bits m i).2 p.1 p.2 (congrArg Units.val he)
    exact ⟨i,Prod.ext hp.1 hp.2⟩

theorem lifted_rows_eq (Q : OperatorPresentationFamily M) (m : ℕ) :
    (fun i => phasePauliUnit 1 (Q.bits m i).1 (Q.bits m i).2) = Q.row m := by
  funext i
  rw [phasePauliUnit_one]
  exact (Q.row_eq m i).symm

/-- No original row or occurrence is dropped, including infinitely many repeats. -/
def toPhysical (Q : OperatorPresentationFamily M) : PhysicalPresentationFamily.{u} M where
  index := Q.index
  generator := Q.bits
  phase := fun _ _ => 1
  generates m := by rw [Q.lifted_rows_eq m]; exact Q.generates m
  connected m := by rw [Q.lifted_rows_eq m]; exact Q.connected m

@[simp] theorem toPhysical_operators_eq (Q : OperatorPresentationFamily M) (m : ℕ) :
    Q.toPhysical.operators m = Q.row m := Q.lifted_rows_eq m

theorem toPhysical_operator_range (Q : OperatorPresentationFamily M) (m : ℕ) :
    Set.range (Q.toPhysical.operators m) = Set.range (Q.row m) := by
  exact congrArg Set.range (Q.toPhysical_operators_eq m)

/-- Graphs are defined from ACTUAL operators and then proved equal. They are
never defined from an arbitrary choice of binary coordinates. -/
@[simp] theorem toPhysical_graphs_eq (Q : OperatorPresentationFamily M) :
    Q.toPhysical.graphs = Q.graphs := by
  funext m
  exact congrArg physicalOperatorGraph (Q.toPhysical_operators_eq m)

def ofPhysical (P : PhysicalPresentationFamily.{u} M) : OperatorPresentationFamily.{u} M where
  index := P.index
  row := P.operators
  generates := P.generates
  connected := P.connected

@[simp] theorem ofPhysical_graphs_eq (P : PhysicalPresentationFamily.{u} M) :
    (ofPhysical P).graphs = P.graphs := rfl
end OperatorPresentationFamily

/-- Infimum over ALL connected actual invertible operator lists generating the
fixed physical CSS group, in any universe and with arbitrary redundancy. -/
def minimumOperatorIntrinsicDimension (M : CSSMatrixFamily) : EReal :=
  ⨅ Q : OperatorPresentationFamily.{u} M, AssouadDim M.n Q.graphs

/-- Unconditional equality: no supplied Pauli coordinates, code-distance,
covering, geometric, nonempty-domain or infimum-attainment hypothesis. -/
theorem minimumOperatorIntrinsicDimension_eq_physical (M : CSSMatrixFamily) :
    minimumOperatorIntrinsicDimension.{u} M = minimumPhysicalIntrinsicDimension.{u} M := by
  apply le_antisymm
  · apply le_iInf
    intro P
    have h := iInf_le (fun Q : OperatorPresentationFamily.{u} M => AssouadDim M.n Q.graphs)
      (OperatorPresentationFamily.ofPhysical P)
    simpa only [minimumOperatorIntrinsicDimension,
      OperatorPresentationFamily.ofPhysical_graphs_eq] using h
  · apply le_iInf
    intro Q
    have h := iInf_le (fun P : PhysicalPresentationFamily.{u} M => AssouadDim M.n P.graphs) Q.toPhysical
    simpa only [minimumPhysicalIntrinsicDimension,
      OperatorPresentationFamily.toPhysical_graphs_eq] using h

theorem minimumOperatorIntrinsicDimension_eq_finite (M : CSSMatrixFamily) :
    minimumOperatorIntrinsicDimension.{u} M = minimumIntrinsicDimension M.toStabilizerFamily := by
  rw [minimumOperatorIntrinsicDimension_eq_physical, minimumPhysicalIntrinsicDimension_eq_finite]

theorem all_operator_presentations_dimension_lower {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta)
    (Q : OperatorPresentationFamily.{u} M) : (beta : EReal) ≤ AssouadDim M.n Q.graphs := by
  simpa only [OperatorPresentationFamily.toPhysical_graphs_eq] using
    all_physical_presentations_dimension_lower construction Q.toPhysical

/-- beta0=beta over the literal actual-operator domain; ConstructionInputs are
used only at this last coding step, not in the domain equivalence. -/
theorem minimumOperatorIntrinsicDimension_eq {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta) :
    minimumOperatorIntrinsicDimension.{u} M = (beta : EReal) := by
  rw [minimumOperatorIntrinsicDimension_eq_physical]
  exact minimumPhysicalIntrinsicDimension_eq construction

theorem minimumOperatorIntrinsicDimension_eq_and_attained {M : CSSMatrixFamily} {beta : ℝ}
    (construction : ConstructionInputs M.toStabilizerFamily beta) :
    minimumOperatorIntrinsicDimension.{u} M = (beta : EReal) ∧
      ∃ Q : OperatorPresentationFamily.{u} M, AssouadDim M.n Q.graphs = (beta : EReal) := by
  obtain ⟨h,P,hP⟩ := minimumPhysicalIntrinsicDimension_eq_and_attained.{u} construction
  refine ⟨minimumOperatorIntrinsicDimension_eq construction, OperatorPresentationFamily.ofPhysical P, ?_⟩
  simpa only [OperatorPresentationFamily.ofPhysical_graphs_eq] using hP
end
end CSSHilbert