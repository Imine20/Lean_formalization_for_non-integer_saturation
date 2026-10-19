import InitialGap.PrincipalCanonicalNonescape
import InitialGap.CompactBundle
import InitialGap.PrincipalFixedCuspCore
import InitialGap.IntegralOrbitHeight

/-! Uniform-in-level domination by the actual finite compact bundle. The closed
sheet bundle is never identified with a quotient indicator restriction. -/
noncomputable section
open Set MeasureTheory UpperHalfPlane Topology
open scoped ENNReal BigOperators
set_option maxHeartbeats 2000000
namespace InitialGap.PrincipalCompactBundleMass20261016
open AnalyticDensity20261016 CompactContinuation20261016
open PrincipalFixedCuspCore20261016 IntegralOrbitHeight20261016

/-- Exact original-orbit equality supplies the integral translate, in the true order. -/
theorem preimage_fixedHead_integral_orbit (N : ℕ) [NeZero N] (Y : ℝ)
    (g : IntegralGroup) (z : ℍ) (hq : bundleMap N g z ∈ fixedCuspCore N Y) :
    ∃ h : IntegralGroup, ∃ w ∈ fdHead Y, z = h • w := by
  obtain ⟨d, w, hw, he⟩ := Set.mem_iUnion.mp hq
  have heq : principalProjection N (g⁻¹ • z) =
      principalProjection N (d.out⁻¹ • w) := he.symm
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨g * γ.val * d.out⁻¹, w, hw, ?_⟩
  calc
    z = g • (g⁻¹ • z) := (smul_inv_smul g z).symm
    _ = g • (γ.val • (d.out⁻¹ • w)) := congrArg (fun v : ℍ => g • v) hγ.symm
    _ = (g * γ.val * d.out⁻¹) • w := by simp only [mul_smul]

/-- The radius is chosen BEFORE ALL levels and ALL original sheet maps. -/
theorem exists_uniform_compactBase_for_fixedHead (Y : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N : ℕ) [NeZero N], ∀ (g : IntegralGroup) (z : ℍ),
      z ∈ ModularGroup.fd → bundleMap N g z ∈ fixedCuspCore N Y →
        z ∈ compactBase D := by
  obtain ⟨B, _hBpos, hB⟩ := compact_integral_orbit_height_bounded (fdHead Y) (fdHead_compact Y)
  have hd : Continuous (fun z : ℍ => dist z I) := continuous_id.dist continuous_const
  obtain ⟨D, hD⟩ := (fdHead_compact (B/2)).bddAbove_image hd.continuousOn
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro N _ g z hz hq
  obtain ⟨h, w, hw, he⟩ := preimage_fixedHead_integral_orbit N Y g z hq
  have hzB : z.im ≤ B := by rw [he]; exact hB h w hw
  have hzH : z ∈ fdHead (B/2) := ⟨hz, by linarith⟩
  refine ⟨hz, Metric.mem_closedBall.mpr ?_⟩
  exact (hD (Set.mem_image_of_mem (fun z : ℍ => dist z I) hzH)).trans (le_max_left _ _)

/-- Termwise finite-sheet domination uses the actual preimage inclusion. -/
theorem fixedHead_test_le_compactBundle (Y D : ℝ)
    (hD : ∀ (N : ℕ) [NeZero N], ∀ (g : IntegralGroup) (z : ℍ),
      z ∈ ModularGroup.fd → bundleMap N g z ∈ fixedCuspCore N Y → z ∈ compactBase D)
    (N : ℕ) [NeZero N] (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in fixedCuspCore N Y, F q ∂principalBundleMeasure N) ≤
      ∫⁻ q, F q ∂compactBundleMeasure N D := by
  rw [← lintegral_indicator (fixedCuspCore_measurable N Y),
    principalBundle_lintegral N _ (hF.indicator (fixedCuspCore_measurable N Y)),
    compactBundle_lintegral N D F hF]
  apply mul_le_mul_left'
  apply Finset.sum_le_sum
  intro c _
  rw [← lintegral_indicator modularFD_measurable,
    ← lintegral_indicator (compactBase_measurable D)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ ModularGroup.fd
  · by_cases hq : bundleMap N c.out z ∈ fixedCuspCore N Y
    · have hc : z ∈ compactBase D := hD N c.out z hz hq
      simp only [indicator_of_mem hz, indicator_of_mem hq, indicator_of_mem hc]
      exact le_rfl
    · simp only [indicator_of_mem hz, indicator_of_notMem hq]
      exact zero_le _
  · simp only [indicator_of_notMem hz]
    exact zero_le _

/-- UNIFORM-IN-N measure comparison, derived from the true bundle formula. -/
theorem exists_uniform_fixedHead_measure_domination (Y : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (N : ℕ) [NeZero N],
      (principalBundleMeasure N).restrict (fixedCuspCore N Y) ≤ compactBundleMeasure N D := by
  obtain ⟨D, hD0, hD⟩ := exists_uniform_compactBase_for_fixedHead Y
  refine ⟨D, hD0, ?_⟩
  intro N _
  apply Measure.le_iff.mpr
  intro s hs
  have h := fixedHead_test_le_compactBundle Y D hD N (s.indicator (fun _ => 1))
    (measurable_const.indicator hs)
  simpa only [lintegral_indicator hs, lintegral_const, Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, mul_one, one_mul] using h

end InitialGap.PrincipalCompactBundleMass20261016
