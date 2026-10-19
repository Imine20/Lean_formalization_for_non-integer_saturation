import Auxiliary.LocalRellich20261016.CellProjection

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Auxiliary.LocalRellich20261016
variable {a b : Plane} {ι : Type*} [Fintype ι]

/-- Each cell integral is preserved by the canonical step projection. -/
theorem Cells.project_preserves_integral (C : Cells a b ι) (i : ι) (u : ScalarL2 a b) :
    (∫ x in C.cell i, C.project u x ∂rectangleMeasure a b) =
      ∫ x in C.cell i, u x ∂rectangleMeasure a b := by
  have hi : C.indicator i ∈ C.stepSpace := Submodule.subset_span (Set.mem_range_self i)
  have hz := Submodule.starProjection_inner_eq_zero (K := C.stepSpace) u (C.indicator i) hi
  have hz' : ⟪C.indicator i, u - C.project u⟫ = 0 := by
    rw [real_inner_comm]
    exact hz
  rw [inner_sub_right] at hz'
  have hu := L2.inner_indicatorConstLp_one (C.measurable i) (C.finite i) u
  have hp := L2.inner_indicatorConstLp_one (C.measurable i) (C.finite i) (C.project u)
  change ⟪C.indicator i, u⟫ = _ at hu
  change ⟪C.indicator i, C.project u⟫ = _ at hp
  linarith

/-- Finite-dimensionality is a theorem about the exact operator range. -/
theorem Cells.project_finiteRange (C : Cells a b ι) :
    FiniteDimensional ℝ (LinearMap.range C.project.toLinearMap) := by
  rw [C.project_range]
  infer_instance

/-- Explicit cell means are genuine Lebesgue means of the L2 representatives. -/
def Cells.mean (C : Cells a b ι) (u : ScalarL2 a b) (i : ι) : ℝ :=
  (∫ x in C.cell i, u x ∂rectangleMeasure a b) / (rectangleMeasure a b).real (C.cell i)

/-- On pairwise disjoint positive-mass cells the projection is exactly cell averaging. -/
theorem Cells.project_eq_sum_means (C : Cells a b ι)
    (hd : Pairwise (fun i j => Disjoint (C.cell i) (C.cell j)))
    (hm : ∀ i, (rectangleMeasure a b).real (C.cell i) ≠ 0) (u : ScalarL2 a b) :
    C.project u = ∑ i, C.mean u i • C.indicator i := by
  classical
  let v := ∑ i, C.mean u i • C.indicator i
  have hmem : v ∈ C.stepSpace :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  have hGram : ∀ i j, ⟪C.indicator i, C.indicator j⟫ =
      if i = j then (rectangleMeasure a b).real (C.cell i) else 0 := by
    intro i j
    change ⟪indicatorConstLp 2 (C.measurable i) (C.finite i) (1 : ℝ),
      indicatorConstLp 2 (C.measurable j) (C.finite j) (1 : ℝ)⟫ = _
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (C.measurable i) (C.measurable j) (C.finite i) (C.finite j)]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Set.disjoint_iff_inter_eq_empty.mp (hd h)]
  have htest : ∀ i, ⟪u - v, C.indicator i⟫ = 0 := by
    intro i
    have hu := L2.inner_indicatorConstLp_one (C.measurable i) (C.finite i) u
    change ⟪C.indicator i, u⟫ = _ at hu
    rw [real_inner_comm, inner_sub_right, hu]
    dsimp [v]
    simp only [inner_sum, inner_smul_right, hGram]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [Cells.mean, div_mul_cancel₀ _ (hm i)]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact htest i
  | zero => simp
  | add w z hw hz ihw ihz => simp [inner_add_right, ihw, ihz]
  | smul r w hw ih => simp [inner_smul_right, ih]

end Auxiliary.LocalRellich20261016
