import InitialGap.HeightLaplacian
import Auxiliary.WeakSpectralSmoothing20261016.SmoothOutputV7
import Auxiliary.WeakSpectralSmoothing20261016.ParameterIntegrabilityV6

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.SphericalMultiplier20261016

def logArea : Measure (ℝ × ℝ) := Measure.map logCoordinates halfPlaneArea

def quotientLogLift (N : ℕ) (F : PrincipalSurface N → ℝ) (a : ℝ × ℝ) : ℝ :=
  F (principalProjection N (logPlane a))

def logCurveSeed (R : ℝ) (c : ℝ → ℝ × ℝ) (t : ℝ) (a : ℝ × ℝ) : ℝ :=
  normalizedSeed R (logPlane (c t)) (logPlane (-a))

lemma ambientAverage_log_curve_eq_convolution (N : ℕ) (R : ℝ)
    (F : PrincipalSurface N → ℝ) (c : ℝ → ℝ × ℝ) (t : ℝ) :
    ambientAverage R (logPlane (c t)) (fun w => F (principalProjection N w)) =
      convolution (quotientLogLift N F) (logCurveSeed R c t)
        (ContinuousLinearMap.mul ℝ ℝ) logArea 0 := by
  rw [convolution_mul]
  have hm := logCoordinates.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := halfPlaneArea) (fun a => quotientLogLift N F a * logCurveSeed R c t (0-a))
  change (∫ a, quotientLogLift N F a * logCurveSeed R c t (0-a) ∂logArea) =
    ∫ w, quotientLogLift N F (logCoordinates w) *
      logCurveSeed R c t (0-logCoordinates w) ∂halfPlaneArea at hm
  rw [hm]
  apply integral_congr_ae
  exact Eventually.of_forall (fun w => by
    have hw : logPlane (logCoordinates w) = w := logCoordinates.symm_apply_apply w
    simp only [quotientLogLift,logCurveSeed,zero_sub,neg_neg,hw,mul_comm])

lemma quotientLogLift_locallyIntegrable (N : ℕ) [NeZero N]
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) :
    LocallyIntegrable (quotientLogLift N F) logArea := by
  apply (locallyIntegrable_map_homeomorph logCoordinates
    (f := quotientLogLift N F) (μ := halfPlaneArea)).2
  have he : quotientLogLift N F ∘ logCoordinates = fun w => F (principalProjection N w) := by
    funext w
    have hw : logPlane (logCoordinates w) = w := logCoordinates.symm_apply_apply w
    simp only [Function.comp_apply,quotientLogLift,hw]
  rw [he]
  exact lift_locallyIntegrable N hF hi

/-- Actual second differentiation under the normalized seed integral along any smooth log curve.
Every support and local integrability condition is derived for this actual kernel. -/
lemma ambientAverage_log_curve_second (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N))
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c) (t₀ : ℝ) :
    deriv (deriv (fun t => ambientAverage R (logPlane (c t))
      (fun w => F (principalProjection N w)))) t₀ =
    ∫ a, quotientLogLift N F a *
      parameterDerivative (parameterDerivative (logCurveSeed R c)) t₀ (-a) ∂logArea := by
  have he : (fun t => ambientAverage R (logPlane (c t))
      (fun w => F (principalProjection N w))) =
      fun t => convolution (quotientLogLift N F) (logCurveSeed R c t)
        (ContinuousLinearMap.mul ℝ ℝ) logArea 0 :=
    funext (ambientAverage_log_curve_eq_convolution N R F c)
  rw [he]
  obtain ⟨K,hK,hSupport⟩ := logSeed_support_uniform hR (logPlane (c t₀))
  let s := {t : ℝ | dist (logPlane (c t)) (logPlane (c t₀)) < 1}
  have hs : IsOpen s := isOpen_lt
    ((logCoordinates.symm.continuous.comp hc.continuous).dist continuous_const) continuous_const
  have ht₀ : t₀ ∈ s := by simp [s]
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2)) := by
    apply ContDiff.prodMk
    · exact hc.comp contDiff_fst
    · exact contDiff_snd.neg
  have hg : ContDiff ℝ ∞ (Function.uncurry (logCurveSeed R c)) := by
    change ContDiff ℝ ∞ ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) ∘
        fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2))
    exact (logSeed_contDiff R).comp hmap
  exact parameter_convolution_second_deriv hs hK
    (fun t a ht ha => hSupport (c t) a ht ha)
    (quotientLogLift_locallyIntegrable N hF hi) hg.contDiffOn ht₀

lemma ambientAverage_log_curve_deriv (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N))
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c) (t₀ : ℝ) :
    deriv (fun t => ambientAverage R (logPlane (c t))
      (fun w => F (principalProjection N w))) t₀ =
    ∫ a, quotientLogLift N F a *
      parameterDerivative (logCurveSeed R c) t₀ (-a) ∂logArea := by
  have he : (fun t => ambientAverage R (logPlane (c t))
      (fun w => F (principalProjection N w))) =
      fun t => convolution (quotientLogLift N F) (logCurveSeed R c t)
        (ContinuousLinearMap.mul ℝ ℝ) logArea 0 :=
    funext (ambientAverage_log_curve_eq_convolution N R F c)
  rw [he]
  obtain ⟨K,hK,hSupport⟩ := logSeed_support_uniform hR (logPlane (c t₀))
  let s := {t : ℝ | dist (logPlane (c t)) (logPlane (c t₀)) < 1}
  have hs : IsOpen s := isOpen_lt
    ((logCoordinates.symm.continuous.comp hc.continuous).dist continuous_const) continuous_const
  have ht₀ : t₀ ∈ s := by simp [s]
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2)) := by
    apply ContDiff.prodMk
    · exact hc.comp contDiff_fst
    · exact contDiff_snd.neg
  have hg : ContDiff ℝ ∞ (Function.uncurry (logCurveSeed R c)) := by
    change ContDiff ℝ ∞ ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) ∘
        fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2))
    exact (logSeed_contDiff R).comp hmap
  exact (parameter_convolution_hasDerivAt hs hK
    (fun t a ht ha => hSupport (c t) a ht ha)
    (quotientLogLift_locallyIntegrable N hF hi) (hg.of_le (by simp)).contDiffOn ht₀).deriv

lemma ambientAverage_log_partialXX_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) (p : ℝ × ℝ) :
    partialXX (fun p => ambientAverage R (logPlane p)
      (fun w => F (principalProjection N w))) p =
    ∫ a, quotientLogLift N F a *
      parameterDerivative (parameterDerivative (logCurveSeed R (fun t => (t,p.2)))) p.1 (-a) ∂logArea := by
  exact ambientAverage_log_curve_second N hR hF hi (fun t => (t,p.2))
    (contDiff_id.prodMk contDiff_const) p.1

lemma ambientAverage_log_partialYY_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) (p : ℝ × ℝ) :
    partialYY (fun p => ambientAverage R (logPlane p)
      (fun w => F (principalProjection N w))) p =
    ∫ a, quotientLogLift N F a *
      parameterDerivative (parameterDerivative (logCurveSeed R (fun t => (p.1,t)))) p.2 (-a) ∂logArea := by
  exact ambientAverage_log_curve_second N hR hF hi (fun t => (p.1,t))
    (contDiff_const.prodMk contDiff_id) p.2

lemma logCurveSeed_derivative_integrable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N))
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c) (t₀ : ℝ) :
    Integrable (fun a => quotientLogLift N F a *
      parameterDerivative (logCurveSeed R c) t₀ (-a)) logArea ∧
    Integrable (fun a => quotientLogLift N F a *
      parameterDerivative (parameterDerivative (logCurveSeed R c)) t₀ (-a)) logArea := by
  obtain ⟨K,hK,hSupport⟩ := logSeed_support_uniform hR (logPlane (c t₀))
  let s := {t : ℝ | dist (logPlane (c t)) (logPlane (c t₀)) < 1}
  have hs : IsOpen s := isOpen_lt
    ((logCoordinates.symm.continuous.comp hc.continuous).dist continuous_const) continuous_const
  have ht₀ : t₀ ∈ s := by simp [s]
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2)) := by
    apply ContDiff.prodMk
    · exact hc.comp contDiff_fst
    · exact contDiff_snd.neg
  have hg : ContDiff ℝ ∞ (Function.uncurry (logCurveSeed R c)) := by
    change ContDiff ℝ ∞ ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) ∘
        fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2))
    exact (logSeed_contDiff R).comp hmap
  exact ⟨parameterDerivative_mul_integrable hs hK
      (fun t a ht ha => hSupport (c t) a ht ha)
      (quotientLogLift_locallyIntegrable N hF hi) hg.contDiffOn ht₀,
    parameterSecondDerivative_mul_integrable hs hK
      (fun t a ht ha => hSupport (c t) a ht ha)
      (quotientLogLift_locallyIntegrable N hF hi) hg.contDiffOn ht₀⟩

lemma logCurveSeed_contDiff (R : ℝ) (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (Function.uncurry (logCurveSeed R c)) := by
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2)) := by
    apply ContDiff.prodMk
    · exact hc.comp contDiff_fst
    · exact contDiff_snd.neg
  change ContDiff ℝ ∞ ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    normalizedSeed R (logPlane p.1) (logPlane p.2)) ∘
      fun p : ℝ × (ℝ × ℝ) => (c p.1,-p.2))
  exact (logSeed_contDiff R).comp hmap

#print axioms ambientAverage_log_partialXX_integral
#print axioms ambientAverage_log_partialYY_integral
#print axioms ambientAverage_log_curve_second
end Auxiliary.WeakSpectralSmoothing20261016
