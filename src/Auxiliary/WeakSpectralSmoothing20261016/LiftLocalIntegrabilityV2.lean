import Auxiliary.WeakSpectralSmoothing20261016.WeightedUnfoldV5
import Auxiliary.WeakSpectralSmoothing20261016.RowJensenV4
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.PrincipalClosedGradient20261016

lemma normalizedSeed_mul_lift_integrable (N : ℕ) [NeZero N] {R : ℝ}
    (hR : 0 < R) (z : ℍ) {F : PrincipalSurface N → ℝ}
    (hF : StronglyMeasurable F) (hi : Integrable F (principalBundleMeasure N)) :
    Integrable (fun w => normalizedSeed R z w * F (principalProjection N w)) halfPlaneArea := by
  have hq : Integrable F ((principalBundleMeasure N).withDensity
      (normalizedQuotientKernel N R (principalProjection N z))) := by
    apply (integrable_withDensity_iff_integrable_smul'
      (normalizedKernel_section_measurable N R _)
      (Eventually.of_forall (fun q => lt_top_iff_ne_top.mpr
        (normalizedQuotientKernel_ne_top N hR _ q)))).2
    exact kernelRow_mul_integrable N hR _ hi
  rw [← weighted_projection_map N R z] at hq
  have ha := hq.comp_measurable (principalProjection_measurable N)
  have hh := (integrable_withDensity_iff_integrable_smul'
    (((smoothSeed_continuous R z).div_const _).measurable.ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).1 ha
  change Integrable (fun w => (ENNReal.ofReal (normalizedSeed R z w)).toReal *
    F (principalProjection N w)) halfPlaneArea at hh
  simpa only [ENNReal.toReal_ofReal (normalizedSeed_nonneg hR z _), smul_eq_mul,
    Function.comp_apply] using hh

/-- Original quotient L1 functions lift to locally L1 functions for actual hyperbolic area.
The proof obtains a positive larger seed on each compact set, rather than assuming local L1. -/
lemma lift_integrableOn_compact (N : ℕ) [NeZero N]
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) (K : Set ℍ) (hK : IsCompact K) :
    IntegrableOn (fun w => F (principalProjection N w)) K halfPlaneArea := by
  have hp : Continuous (pointPair I) := by
    have he : pointPair I = fun w => (Real.cosh (dist I w) - 1) / 2 := funext (pointPair_eq I)
    rw [he]
    fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpos : ∀ w ∈ K, 0 < normalizedSeed R I w := by
    intro w hw
    apply div_pos (smoothSeed_pos hR I w _) (seed_mass_pos hR I)
    have hh := (le_abs_self (pointPair I w)).trans (by simpa [Real.norm_eq_abs] using hB w hw)
    dsimp [R]
    linarith [le_max_left B 0]
  have hc : ContinuousOn (fun w => (normalizedSeed R I w)⁻¹) K :=
    ((smoothSeed_continuous R I).div_const _).continuousOn.inv₀ (fun w hw => ne_of_gt (hpos w hw))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  have hweighted := (normalizedSeed_mul_lift_integrable N hR I hF hi).norm.const_mul C
  apply hweighted.integrableOn.mono'
    ((hF.comp_measurable (principalProjection_measurable N)).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
  have hn := hC w hw
  calc
    ‖F (principalProjection N w)‖ =
        ‖(normalizedSeed R I w)⁻¹‖ * ‖normalizedSeed R I w * F (principalProjection N w)‖ := by
          rw [norm_mul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ (ne_of_gt (hpos w hw)), norm_one, one_mul]
    _ ≤ C * ‖normalizedSeed R I w * F (principalProjection N w)‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)

lemma lift_locallyIntegrable (N : ℕ) [NeZero N]
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) :
    LocallyIntegrable (fun w => F (principalProjection N w)) halfPlaneArea :=
  locallyIntegrable_iff.mpr (fun K hK => lift_integrableOn_compact N hF hi K hK)

#print axioms lift_locallyIntegrable
end Auxiliary.WeakSpectralSmoothing20261016
