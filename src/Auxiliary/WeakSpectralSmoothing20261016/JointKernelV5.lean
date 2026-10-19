import Auxiliary.WeakSpectralSmoothing20261016.JointLocalFiniteV2
import Auxiliary.WeakSpectralSmoothing20261016.SeedSymmetryV2
import Auxiliary.WeakSpectralSmoothing20261016.PointwiseRegularizationV3
import InitialGap.PrincipalChartMeasure

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.PrincipalLocalHomeomorphism20261016 InitialGap.PrincipalChartMeasure20261016

lemma normalizedSeed_joint_continuous (R : ℝ) :
    Continuous (fun p : ℍ × ℍ => normalizedSeed R p.1 p.2) := by
  have he : (fun p : ℍ × ℍ => normalizedSeed R p.1 p.2) =
      fun p => Real.smoothTransition (1 - ((Real.cosh (dist p.1 p.2) - 1) / 2) / R) /
        (∫ w, smoothSeed R I w ∂halfPlaneArea) := by
    funext p
    simp only [normalizedSeed, seed_mass_center]
    simp only [smoothSeed, pointPair_eq]
  rw [he]
  fun_prop

lemma kernelRow_projection (N : ℕ) {R : ℝ} (hR : 0 < R) (z w : ℍ) :
    kernelRow N R (principalProjection N z) (principalProjection N w) =
      ∑ᶠ h : CongruenceSubgroup.Gamma N, normalizedSeed R z (h • w) := by
  change (∑' h : CongruenceSubgroup.Gamma N, ENNReal.ofReal (normalizedSeed R z (h • w))).toReal = _
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (normalizedSeed_nonneg hR _ _)]
  exact tsum_eq_finsum ((normalizedSeed_joint_locallyFinite N hR).point_finite (z,w))

lemma kernelRow_joint_continuous (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous (fun p : PrincipalSurface N × PrincipalSurface N => kernelRow N R p.1 p.2) := by
  apply ((principalProjection_openQuotient N).prodMap
    (principalProjection_openQuotient N)).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : ℍ × ℍ =>
    kernelRow N R (principalProjection N p.1) (principalProjection N p.2))
  simp_rw [kernelRow_projection N hR]
  apply continuous_finsum _ (normalizedSeed_joint_locallyFinite N hR)
  intro h
  have hc : Continuous (fun w : ℍ => h.val • w) :=
    InitialGap.PrincipalProperAction20261016.integral_action_continuous h.val
  change Continuous (fun p : ℍ × ℍ => normalizedSeed R p.1 (h.val • p.2))
  have hp : Continuous (fun p : ℍ × ℍ => (p.1, h.val • p.2)) :=
    continuous_fst.prodMk (hc.comp continuous_snd)
  have hh := (normalizedSeed_joint_continuous R).comp hp
  exact hh


lemma kernelRow_joint_measurable (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Measurable (fun p : PrincipalSurface N × PrincipalSurface N => kernelRow N R p.1 p.2) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  exact (kernelRow_joint_continuous N hR).measurable

#print axioms kernelRow_joint_measurable
end Auxiliary.WeakSpectralSmoothing20261016
