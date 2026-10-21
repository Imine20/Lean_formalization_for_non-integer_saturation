import InitialGap.PrincipalUnfolding
import InitialGap.PrincipalFree
import InitialGap.ModularArea

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

lemma periodization_on_injective_set (N : ℕ) (hN : 3 ≤ N) (s : Set ℍ)
    (hs : Set.InjOn (principalProjection N) s) {z : ℍ} (hz : z ∈ s) :
    principalPeriodization N (s.indicator (fun _ => (1 : ℝ≥0∞))) z = 1 := by
  classical
  unfold principalPeriodization
  rw [tsum_eq_single (1 : CongruenceSubgroup.Gamma N)]
  · simpa using Set.indicator_of_mem hz (fun _ => (1 : ℝ≥0∞))
  · intro h hh
    apply Set.indicator_of_notMem
    intro hmem
    have hfix : h • z = z := hs hmem hz (principalProjection_smul N h z)
    exact hh (principal_action_free N hN h z hfix)

lemma quotientPeriodization_indicator (N : ℕ) (hN : 3 ≤ N) (s : Set ℍ)
    (hs : Set.InjOn (principalProjection N) s) :
    quotientPeriodization N (s.indicator (fun _ => (1 : ℝ≥0∞))) =
      (principalProjection N '' s).indicator (fun _ => 1) := by
  classical
  funext q
  by_cases hq : q ∈ principalProjection N '' s
  · obtain ⟨z,hz,rfl⟩ := hq
    rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hz)]
    exact periodization_on_injective_set N hN s hs hz
  · rw [Set.indicator_of_notMem hq]
    rw [← Quotient.out_eq' q]
    change (∑' h : CongruenceSubgroup.Gamma N,
      s.indicator (fun _ => (1 : ℝ≥0∞)) (h • q.out)) = 0
    apply ENNReal.tsum_eq_zero.mpr
    intro h
    apply Set.indicator_of_notMem
    intro hmem
    apply hq
    refine ⟨h • q.out,hmem,?_⟩
    rw [principalProjection_smul]
    exact Quotient.out_eq' q

/-- Measurable injective charts have measurable images in the actual orbit quotient. -/
theorem injective_projection_image_measurable (N : ℕ) (hN : 3 ≤ N)
    (s : Set ℍ) (hsm : MeasurableSet s) (hs : Set.InjOn (principalProjection N) s) :
    MeasurableSet (principalProjection N '' s) := by
  have hm := quotientPeriodization_measurable N (s.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hsm)
  rw [quotientPeriodization_indicator N hN s hs] at hm
  have he : principalProjection N '' s =
      (fun q => (principalProjection N '' s).indicator (fun _ => (1 : ℝ≥0∞)) q) ⁻¹' {1} := by
    ext q
    by_cases hq : q ∈ principalProjection N '' s <;> simp [hq]
  rw [he]
  exact hm (measurableSet_singleton 1)

/-- Exact covering-area characterization: every measurable injective chart preserves area.
This is a theorem about actual quotient sets, not a supplied measure certificate. -/
theorem quotient_area_on_injective_set (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (s : Set ℍ) (hsm : MeasurableSet s) (hs : Set.InjOn (principalProjection N) s) :
    principalBundleMeasure N (principalProjection N '' s) = halfPlaneArea s := by
  have hu := principal_unfolding N (s.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hsm)
  rw [quotientPeriodization_indicator N hN s hs,
    lintegral_indicator (injective_projection_image_measurable N hN s hsm hs),
    lintegral_indicator hsm] at hu
  simpa using hu

/-- The constructed quotient has finite mass, with an explicit arithmetic index bound. -/
theorem principal_mass_bound (N : ℕ) [NeZero N] :
    principalBundleMeasure N Set.univ ≤
      Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) := by
  rw [principalBundle_mass]
  calc
    _ ≤ (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) * 2 :=
      mul_le_mul_of_nonneg_left modular_area_le_two zero_le
    _ = _ := by
      rw [mul_right_comm, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem principal_mass_finite (N : ℕ) [NeZero N] :
    principalBundleMeasure N Set.univ < ⊤ :=
  lt_of_le_of_lt (principal_mass_bound N) (by simp)

end
end InitialGap.CanonicalUnfolding20261016
