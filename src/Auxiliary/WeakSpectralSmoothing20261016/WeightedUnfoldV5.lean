import Auxiliary.WeakSpectralSmoothing20261016.AmbientApproximationV2
import Auxiliary.WeakSpectralSmoothing20261016.KernelRowsV2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016

lemma normalizedKernel_section_measurable (N : ℕ) (R : ℝ) (q : PrincipalSurface N) :
    Measurable (normalizedQuotientKernel N R q) := by
  apply automorphicKernel_section_measurable
  intro z
  exact ((smoothSeed_continuous R z).div_const _).measurable.ennreal_ofReal

/-- The genuine weighted ambient measure pushes forward to the genuine quotient row. -/
lemma weighted_projection_map (N : ℕ) [NeZero N] (R : ℝ) (z : ℍ) :
    Measure.map (principalProjection N)
      (halfPlaneArea.withDensity (fun w => ENNReal.ofReal (normalizedSeed R z w))) =
    (principalBundleMeasure N).withDensity
      (normalizedQuotientKernel N R (principalProjection N z)) := by
  have hm (v : ℍ) : Measurable (fun w => ENNReal.ofReal (normalizedSeed R v w)) :=
    ((smoothSeed_continuous R v).div_const _).measurable.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (principalProjection_measurable N)]
  trans ∫⁻ w, ENNReal.ofReal (normalizedSeed R z w) * F (principalProjection N w) ∂halfPlaneArea
  · exact lintegral_withDensity_eq_lintegral_mul _ (hm z) (hF.comp (principalProjection_measurable N))
  rw [lintegral_withDensity_eq_lintegral_mul _ (normalizedKernel_section_measurable N R _) hF]
  exact (automorphicKernel_weighted_unfold N _
    (fun g v w => congrArg ENNReal.ofReal (normalizedSeed_invariant R g v w)) hm z F hF).symm

lemma kernelRow_integral_unfold (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (z : ℍ) {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F) :
    (∫ q, kernelRow N R (principalProjection N z) q * F q ∂principalBundleMeasure N) =
      ambientAverage R z (fun w => F (principalProjection N w)) := by
  have hq := integral_withDensity_eq_integral_toReal_smul (μ := principalBundleMeasure N)
    (normalizedKernel_section_measurable N R (principalProjection N z))
    (Filter.Eventually.of_forall (fun q => lt_top_iff_ne_top.mpr (normalizedQuotientKernel_ne_top N hR _ q))) F
  have ha := integral_withDensity_eq_integral_toReal_smul (μ := halfPlaneArea)
    (f := fun w => ENNReal.ofReal (normalizedSeed R z w))
    (((smoothSeed_continuous R z).div_const _).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (fun w => F (principalProjection N w))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (normalizedSeed_nonneg hR z _)] at ha
  change (∫ q, F q ∂(principalBundleMeasure N).withDensity
    (normalizedQuotientKernel N R (principalProjection N z))) =
      (∫ q, kernelRow N R (principalProjection N z) q * F q ∂principalBundleMeasure N) at hq
  rw [← hq, ← weighted_projection_map N R z,
    integral_map_of_stronglyMeasurable (principalProjection_measurable N) hF, ha]
  rfl

#print axioms kernelRow_integral_unfold
end Auxiliary.WeakSpectralSmoothing20261016
