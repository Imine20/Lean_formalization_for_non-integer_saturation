import InitialGap.PrincipalActualCutoffTransport

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalCutoffLimits20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalWeightedCutoff20261016
open PrincipalWeightedL2Transport20261016 PrincipalActualCutoffTransport20261016
open PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalInvariantEnergy20261016 PrincipalCutoffGradient20261016
open PrincipalScalarLocalControl20261016 PrincipalMeasurableGradient20261016
open PrincipalFrameRotation20261016 PrincipalHyperbolicDifferential20261016

variable (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ (complexChart N hN q).target)

include hχ in
lemma cutoff_zero_outside {w : ℂ} (hw : w ∉ (complexChart N hN q).target) : χ w = 0 := by
  by_contra hn
  exact hw (hχ (by rw [← χ.tsupport_eq]; exact subset_closure hn))

include hχ in
lemma cutoff_upper : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im} :=
  fun w hw => complexChart_target_im_pos N hN q w (hχ hw)

include hχ in
lemma scalarCutoff_ae (f : compactSmoothSpace N) :
    (scalarCutoff N hN q c χ (scalarOperator N f) : ℂ → ℝ) =ᵐ[volume]
      (fun w => χ w * scalarLift N f w) := by
  have h := (weightedL2_ae N hN q (χ : ℂ → ℝ) χ.continuous.measurable
    (cutoffHeight c χ) (le_max_left _ _) (scalar_coefficient_bound N hN q c χ)
    (scalarOperator N f)).trans (weightedFn_ae N hN q (χ : ℂ → ℝ) (scalarOperator_ae N f))
  apply h.trans
  apply ae_of_all
  intro w
  by_cases hw : w ∈ (complexChart N hN q).target
  · simp only [weightedFn, Set.indicator_of_mem hw, complexChart_inverse_projection]
    rfl
  · simp [weightedFn, hw, cutoff_zero_outside N hN q c χ hχ hw]

/-- The actual cutoff scalar class agrees with the bounded transport. -/
lemma scalarCutoff_class (f : compactSmoothSpace N) :
    (cutoffLift_memLp N f c χ (cutoff_upper N hN q c χ hχ)).toLp
      (fun w => χ w * scalarLift N f w) = scalarCutoff N hN q c χ (scalarOperator N f) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (scalarCutoff_ae N hN q c χ hχ f).symm

/-- Actual scalar cutoff convergence for an arbitrary sequence in the original core. -/
theorem core_cutoff_scalar_tendsto_zero [Fact (3 ≤ N)]
    (u : ℕ → scalarL2Core N)
    (hu : Tendsto (fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0)) :
    Tendsto (fun j => (cutoffLift_memLp N ((scalarCoreEquiv N).symm (u j)) c χ
      (cutoff_upper N hN q c χ hχ)).toLp
      (fun w => χ w * scalarLift N ((scalarCoreEquiv N).symm (u j)) w)) atTop (𝓝 0) := by
  simp only [scalarCutoff_class N hN q c χ hχ, scalarOperator_coreRepresentative]
  change Tendsto ((scalarCutoff N hN q c χ) ∘
    fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0)
  simpa only [map_zero] using ((scalarCutoff N hN q c χ).continuous.tendsto 0).comp hu

include hχ in
lemma derivativeCutoff_ae (f : compactSmoothSpace N) (v : ℂ) :
    (derivativeCutoff N hN q c χ v (scalarOperator N f) : ℂ → ℝ) =ᵐ[volume]
      (fun w => fderiv ℝ (χ : ℂ → ℝ) w v * scalarLift N f w) := by
  have h := (weightedL2_ae N hN q (fun w => fderiv ℝ (χ : ℂ → ℝ) w v)
    (((show ContDiff ℝ ∞ (χ : ℂ → ℝ) from χ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    (cutoffHeight c χ * derivativeBound c χ v)
    (mul_nonneg (le_max_left _ _) (derivativeBound_nonneg c χ v))
    (derivative_coefficient_bound N hN q c χ v) (scalarOperator N f)).trans
      (weightedFn_ae N hN q _ (scalarOperator_ae N f))
  apply h.trans
  apply ae_of_all
  intro w
  by_cases hw : w ∈ (complexChart N hN q).target
  · simp only [weightedFn, Set.indicator_of_mem hw, complexChart_inverse_projection]
    rfl
  · have ht : w ∉ tsupport (χ : ℂ → ℝ) := fun hs => hw (hχ (by simpa [χ.tsupport_eq] using hs))
    simp [weightedFn, hw, (HasFDerivAt.of_notMem_tsupport ℝ ht).fderiv]

lemma vectorCoefficient_frame (f : compactSmoothSpace N) {w : ℂ}
    (hw : w ∈ (complexChart N hN q).target) :
    vectorCoefficient N hN c χ w * frameGradient N hN f ((complexChart N hN q).symm w) =
      (χ w : ℂ) * gradientCoordinates (fderiv ℝ (scalarLift N f) w) := by
  have hy := complexChart_target_im_pos N hN q w hw
  have hr : frameRotation N hN (UpperHalfPlane.ofComplex w) ≠ 0 := by
    intro he
    have hh := PrincipalLocalEnergyTransport20261016.frameRotation_norm N hN (UpperHalfPlane.ofComplex w)
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  have hc : complexCoordinate.symm w = UpperHalfPlane.ofComplex w := rfl
  rw [complexChart_inverse_projection, hc,
    frameGradient_rotation N hN f f.property.1.differentiable,
    vectorCoefficient, mul_assoc, inv_mul_cancel_left₀ hr, orthonormalGradient]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  change (↑(χ w / w.im) : ℂ) * (↑w.im * gradientCoordinates (fderiv ℝ (scalarLift N f) w)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hy.ne']

include hχ in
lemma vectorCutoff_ae (f : compactSmoothSpace N) :
    (vectorCutoff N hN q c χ (gradientOperator N hN f) : ℂ → ℂ) =ᵐ[volume]
      (fun w => (χ w : ℂ) * gradientCoordinates (fderiv ℝ (scalarLift N f) w)) := by
  have hg : (gradientOperator N hN f : PrincipalSurface N → ℂ) =ᵐ[principalBundleMeasure N]
      frameGradient N hN f := gradientL2_ae N hN f f.property.1 f.property.2
  have h := (weightedL2_ae N hN q (vectorCoefficient N hN c χ)
    (vectorCoefficient_measurable N hN c χ) 1 zero_le_one
    (vector_coefficient_bound N hN q c χ) (gradientOperator N hN f)).trans
      (weightedFn_ae N hN q _ hg)
  apply h.trans
  apply ae_of_all
  intro w
  by_cases hw : w ∈ (complexChart N hN q).target
  · rw [weightedFn, Set.indicator_of_mem hw]
    exact vectorCoefficient_frame N hN q c χ f hw
  · simp [weightedFn, hw, cutoff_zero_outside N hN q c χ hχ hw]

/-- Directional contraction in Euclidean L². -/
def directionL2 (v : ℂ) : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  (innerSL ℝ v).compLpL 2 volume

lemma directionL2_ae (v : ℂ) (g : Lp ℂ 2 (volume : Measure ℂ)) :
    (directionL2 v g : ℂ → ℝ) =ᵐ[volume] (fun w => inner ℝ (g w) v) := by
  have h := (innerSL ℝ v).coeFn_compLpL (p := 2) g
  filter_upwards [h] with w hw
  simpa [directionL2, real_inner_comm] using hw

lemma gradientCoordinates_inner (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    inner ℝ (gradientCoordinates L) v = L v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  calc
    _ = v.re * L 1 + v.im * L Complex.I := by
      simp [gradientCoordinates, Complex.inner]
    _ = L v := by
      conv_rhs => rw [hv, map_add, map_smul, map_smul]
      simp [smul_eq_mul]

/-- Exact L² product-rule decomposition with the actual inverse frame rotation. -/
lemma cutoffDerivative_class (f : compactSmoothSpace N) (v : ℂ) :
    (cutoffLift_derivative_memLp N f c χ (cutoff_upper N hN q c χ hχ) v).toLp
      (fun w => fderiv ℝ (fun x => χ x * scalarLift N f x) w v) =
      directionL2 v (vectorCutoff N hN q c χ (gradientOperator N hN f)) +
        derivativeCutoff N hN q c χ v (scalarOperator N f) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (cutoffLift_derivative_memLp N f c χ
      (cutoff_upper N hN q c χ hχ) v),
    Lp.coeFn_add (directionL2 v (vectorCutoff N hN q c χ (gradientOperator N hN f)))
      (derivativeCutoff N hN q c χ v (scalarOperator N f)),
    directionL2_ae v (vectorCutoff N hN q c χ (gradientOperator N hN f)),
    vectorCutoff_ae N hN q c χ hχ f, derivativeCutoff_ae N hN q c χ hχ f v]
    with w hd ha hi hg hs
  rw [hd, ha, Pi.add_apply, hi, hg, hs,
    cutoffLift_derivative N f c χ (cutoff_upper N hN q c χ hχ)]
  rw [← Complex.real_smul, real_inner_smul_left, gradientCoordinates_inner]
  ring

/-- From only the original scalar and gradient convergences, the actual
cutoff directional derivatives converge to the rotated contracted limit. -/
theorem core_cutoff_derivative_tendsto [hFact : Fact (3 ≤ N)]
    (u : ℕ → scalarL2Core N) (g : Lp ℂ 2 (principalBundleMeasure N))
    (hu : Tendsto (fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0))
    (hg : Tendsto (fun j => l2GradientOperator N (u j)) atTop (𝓝 g)) (v : ℂ) :
    Tendsto (fun j => (cutoffLift_derivative_memLp N ((scalarCoreEquiv N).symm (u j)) c χ
      (cutoff_upper N hN q c χ hχ) v).toLp
      (fun w => fderiv ℝ (fun x => χ x * scalarLift N ((scalarCoreEquiv N).symm (u j)) x) w v))
      atTop (𝓝 (directionL2 v (vectorCutoff N hN q c χ g))) := by
  have he : hN = hFact.out := Subsingleton.elim _ _
  subst hN
  simp only [cutoffDerivative_class N hFact.out q c χ hχ, scalarOperator_coreRepresentative]
  have hg' := ((directionL2 v).continuous.tendsto (vectorCutoff N hFact.out q c χ g)).comp
    (((vectorCutoff N hFact.out q c χ).continuous.tendsto g).comp hg)
  have hu' := ((derivativeCutoff N hFact.out q c χ v).continuous.tendsto 0).comp hu
  simpa only [Function.comp, map_zero, add_zero, l2GradientOperator, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] using hg'.add hu'

end InitialGap.PrincipalCutoffLimits20261016
