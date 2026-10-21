import Auxiliary.WeakSpectralSmoothing20261016.CompactSeedV2

noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016 InitialGap.SphericalMultiplier20261016

lemma normalizedSeed_weight_integrable {R : ℝ} (hR : 0 < R) (z : ℍ)
    {f : ℍ → ℝ} (hf : Continuous f) :
    Integrable (fun w => normalizedSeed R z w * f w) halfPlaneArea := by
  have hi := (cutoff_continuous_integrable hR.le z hf.norm).div_const
    (∫ w, smoothSeed R z w ∂halfPlaneArea)
  apply hi.mono' (((smoothSeed_continuous R z).div_const _).mul hf).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  change ‖(smoothSeed R z w / (∫ v, smoothSeed R z v ∂halfPlaneArea)) * f w‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (smoothSeed_nonneg R z w) (seed_mass_pos hR z).le)]
  change smoothSeed R z w / _ * ‖f w‖ ≤ _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (smoothSeed_le_cutoff hR z w) (norm_nonneg (f w)))
    (seed_mass_pos hR z).le

lemma normalizedSeed_ne_zero_dist {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hsmall : R ≤ (Real.cosh δ - 1) / 2) (z w : ℍ)
    (hn : normalizedSeed R z w ≠ 0) : dist z w < δ := by
  have hp : pointPair z w < R := by
    by_contra hnot
    exact hn (normalizedSeed_zero hR z w (le_of_not_gt hnot))
  rw [pointPair_eq] at hp
  have hc : Real.cosh (dist z w) < Real.cosh δ := by linarith
  simpa only [abs_of_nonneg dist_nonneg, abs_of_pos hδ] using Real.cosh_lt_cosh.mp hc

def ambientAverage (R : ℝ) (z : ℍ) (f : ℍ → ℝ) : ℝ :=
  ∫ w, normalizedSeed R z w * f w ∂halfPlaneArea

lemma ambientAverage_error {R δ ε : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hsmall : R ≤ (Real.cosh δ - 1) / 2) (z : ℍ) {f : ℍ → ℝ} (hf : Continuous f)
    (hlocal : ∀ w, dist z w < δ → ‖f w - f z‖ ≤ ε) :
    ‖ambientAverage R z f - f z‖ ≤ ε := by
  have hi := normalizedSeed_weight_integrable hR z hf
  have hc := (normalizedSeed_integrable hR z).mul_const (f z)
  have he : ambientAverage R z f - f z =
      ∫ w, normalizedSeed R z w * (f w - f z) ∂halfPlaneArea := by
    rw [show (fun w => normalizedSeed R z w * (f w - f z)) =
      (fun w => normalizedSeed R z w * f w - normalizedSeed R z w * f z) by
        funext w; ring, integral_sub hi hc, integral_mul_const, normalizedSeed_mass hR z, one_mul]
    rfl
  rw [he]
  calc
    _ ≤ ∫ w, normalizedSeed R z w * ε ∂halfPlaneArea := by
      apply norm_integral_le_of_norm_le ((normalizedSeed_integrable hR z).mul_const ε)
      exact Filter.Eventually.of_forall (fun w => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalizedSeed_nonneg hR z w)]
        by_cases hn : normalizedSeed R z w = 0
        · simp [hn]
        · exact mul_le_mul_of_nonneg_left
            (hlocal w (normalizedSeed_ne_zero_dist hR hδ hsmall z w hn))
            (normalizedSeed_nonneg hR z w))
    _ = ε := by rw [integral_mul_const, normalizedSeed_mass hR z, one_mul]

/-- Pointwise approximation for every continuous function on the ACTUAL hyperbolic
plane. This is not yet the strong L2 approximation theorem on the quotient. -/
lemma ambientAverage_tendsto (z : ℍ) {f : ℍ → ℝ} (hf : Continuous f) :
    Tendsto (fun R : ℝ => ambientAverage R z f) (𝓝[>] 0) (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε/2) (by positivity)
  have ht : 0 < (Real.cosh δ - 1) / 2 := by
    have hc := Real.one_lt_cosh.mpr (ne_of_gt hδ)
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with R hR hRt
  have hb := ambientAverage_error hR hδ (show 0 ≤ ε/2 by positivity) hRt.le z hf
    (fun w hw => (by simpa only [Real.dist_eq, Real.norm_eq_abs] using
      (hd (by simpa only [dist_comm] using hw)).le))
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using hb) (by linarith)

#print axioms ambientAverage_tendsto
end Auxiliary.WeakSpectralSmoothing20261016
