import InitialGap.PrincipalWeightedL2Transport

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalActualCutoffTransport20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalWeightedCutoff20261016
open PrincipalWeightedL2Transport20261016 PrincipalFrameRotation20261016
open PrincipalLocalEnergyTransport20261016

/-- A finite upper height derived from the actual outer ball. -/
def cutoffHeight (c : ℂ) (χ : ContDiffBump c) : ℝ := max 0 (c.im + χ.rOut)

lemma im_le_cutoffHeight (c : ℂ) (χ : ContDiffBump c) {w : ℂ}
    (hw : w ∈ closedBall c χ.rOut) : w.im ≤ cutoffHeight c χ := by
  have hd : ‖w - c‖ ≤ χ.rOut := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hi := Complex.im_le_norm (w - c)
  have hm : c.im + χ.rOut ≤ cutoffHeight c χ := le_max_right _ _
  simp only [Complex.sub_im] at hi
  linarith

lemma scalar_coefficient_bound (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c) :
    ∀ w ∈ (complexChart N hN q).target, w.im * ‖χ w‖ ≤ cutoffHeight c χ := by
  intro w hw
  by_cases hz : χ w = 0
  · simp [hz, cutoffHeight]
  · have hs : w ∈ closedBall c χ.rOut := by
      rw [← χ.tsupport_eq]
      exact subset_closure hz
    rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    calc
      w.im * χ w ≤ w.im * 1 :=
        mul_le_mul_of_nonneg_left χ.le_one (le_of_lt (complexChart_target_im_pos N hN q w hw))
      _ ≤ cutoffHeight c χ := by simpa using im_le_cutoffHeight c χ hs

variable (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c)

/-- Actual scalar cutoff transport, defined on the original quotient L². -/
def scalarCutoff : Lp ℝ 2 (principalBundleMeasure N) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  weightedL2CLM N hN q (χ : ℂ → ℝ) χ.continuous.measurable
    (cutoffHeight c χ) (le_max_left _ _) (scalar_coefficient_bound N hN q c χ)

lemma scalarCutoff_norm (u : Lp ℝ 2 (principalBundleMeasure N)) :
    ‖scalarCutoff N hN q c χ u‖ ≤ cutoffHeight c χ * ‖u‖ :=
  weightedL2_norm N hN q (χ : ℂ → ℝ) χ.continuous.measurable
    (cutoffHeight c χ) (le_max_left _ _) (scalar_coefficient_bound N hN q c χ) u

/-- The actual rotation and inverse height; the chart indicator supplies zero extension. -/
def vectorCoefficient (w : ℂ) : ℂ :=
  (χ w / w.im : ℝ) * (frameRotation N hN (UpperHalfPlane.ofComplex w))⁻¹

lemma vectorCoefficient_measurable : Measurable (vectorCoefficient N hN c χ) := by
  apply Measurable.mul
  · exact Complex.measurable_ofReal.comp (χ.continuous.measurable.div Complex.measurable_im)
  · exact ((frameRotation_measurable N hN).comp ofComplex_measurable).inv

lemma vector_coefficient_bound :
    ∀ w ∈ (complexChart N hN q).target,
      w.im * ‖vectorCoefficient N hN c χ w‖ ≤ 1 := by
  intro w hw
  have hy := complexChart_target_im_pos N hN q w hw
  rw [vectorCoefficient, norm_mul, norm_inv, frameRotation_norm, inv_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg χ.nonneg hy.le)]
  simpa [hy.ne', mul_div_cancel₀] using (χ.le_one (x := w))

/-- Actual vector cutoff transport, with norm at most one from density cancellation. -/
def vectorCutoff : Lp ℂ 2 (principalBundleMeasure N) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
  weightedL2CLM N hN q (vectorCoefficient N hN c χ)
    (vectorCoefficient_measurable N hN c χ) 1 zero_le_one
    (vector_coefficient_bound N hN q c χ)

lemma vectorCutoff_norm (u : Lp ℂ 2 (principalBundleMeasure N)) :
    ‖vectorCutoff N hN q c χ u‖ ≤ ‖u‖ := by
  change ‖weightedL2 N hN q (vectorCoefficient N hN c χ)
    (vectorCoefficient_measurable N hN c χ) 1 zero_le_one
    (vector_coefficient_bound N hN q c χ) u‖ ≤ ‖u‖
  simpa only [one_mul] using weightedL2_norm N hN q (vectorCoefficient N hN c χ)
    (vectorCoefficient_measurable N hN c χ) 1 zero_le_one
    (vector_coefficient_bound N hN q c χ) u

/-- A bound on the actual directional cutoff derivative, derived on its outer ball. -/
lemma derivative_bound_exists (v : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖fderiv ℝ (χ : ℂ → ℝ) w v‖ ≤ B := by
  have hd : Continuous (fun w => fderiv ℝ (χ : ℂ → ℝ) w v) :=
    ((show ContDiff ℝ ∞ (χ : ℂ → ℝ) from χ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (isCompact_closedBall c χ.rOut).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro w
  by_cases hw : w ∈ closedBall c χ.rOut
  · exact (hB w hw).trans (le_max_right _ _)
  · have ht : w ∉ tsupport (χ : ℂ → ℝ) := by simpa [χ.tsupport_eq] using hw
    rw [(HasFDerivAt.of_notMem_tsupport ℝ ht).fderiv]
    simp

 def derivativeBound (v : ℂ) : ℝ := (derivative_bound_exists c χ v).choose

lemma derivativeBound_nonneg (v : ℂ) : 0 ≤ derivativeBound c χ v :=
  (derivative_bound_exists c χ v).choose_spec.1

lemma derivative_coefficient_bound (v : ℂ) :
    ∀ w ∈ (complexChart N hN q).target,
      w.im * ‖fderiv ℝ (χ : ℂ → ℝ) w v‖ ≤ cutoffHeight c χ * derivativeBound c χ v := by
  intro w hw
  by_cases hs : w ∈ closedBall c χ.rOut
  · exact mul_le_mul (im_le_cutoffHeight c χ hs)
      ((derivative_bound_exists c χ v).choose_spec.2 w) (norm_nonneg _)
      (le_max_left _ _)
  · have ht : w ∉ tsupport (χ : ℂ → ℝ) := by simpa [χ.tsupport_eq] using hs
    rw [(HasFDerivAt.of_notMem_tsupport ℝ ht).fderiv]
    simp only [ContinuousLinearMap.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (le_max_left _ _) (derivativeBound_nonneg c χ v)

/-- Actual derivative scalar transport, with a bound independent of the input. -/
def derivativeCutoff (v : ℂ) :
    Lp ℝ 2 (principalBundleMeasure N) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  weightedL2CLM N hN q (fun w => fderiv ℝ (χ : ℂ → ℝ) w v)
    (((show ContDiff ℝ ∞ (χ : ℂ → ℝ) from χ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    (cutoffHeight c χ * derivativeBound c χ v)
    (mul_nonneg (le_max_left _ _) (derivativeBound_nonneg c χ v))
    (derivative_coefficient_bound N hN q c χ v)

lemma derivativeCutoff_norm (v : ℂ) (u : Lp ℝ 2 (principalBundleMeasure N)) :
    ‖derivativeCutoff N hN q c χ v u‖ ≤
      (cutoffHeight c χ * derivativeBound c χ v) * ‖u‖ :=
  weightedL2_norm N hN q (fun w => fderiv ℝ (χ : ℂ → ℝ) w v)
    (((show ContDiff ℝ ∞ (χ : ℂ → ℝ) from χ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    (cutoffHeight c χ * derivativeBound c χ v)
    (mul_nonneg (le_max_left _ _) (derivativeBound_nonneg c χ v))
    (derivative_coefficient_bound N hN q c χ v) u

end InitialGap.PrincipalActualCutoffTransport20261016
