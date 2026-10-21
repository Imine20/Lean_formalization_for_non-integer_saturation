import Auxiliary.WeakSpectralSmoothing20261016.QuotientKernelV2
import InitialGap.ContinuousCutoff
import GraphInterpolation.Periodization

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016 InitialGap.SphericalMultiplier20261016

lemma smoothSeed_hasCompactSupport {R : ℝ} (hR : 0 < R) (z : ℍ) :
    HasCompactSupport (smoothSeed R z) := by
  apply (cutoffRegion_isCompact hR.le z).of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro w hw
    change pointPair z w ≤ R
    by_contra hn
    exact hw (smoothSeed_zero hR z w (le_of_lt (lt_of_not_ge hn)))
  · have hc : Continuous (pointPair z) := by
      have he : pointPair z = fun w => (Real.cosh (dist z w) - 1) / 2 := funext (pointPair_eq z)
      rw [he]
      fun_prop
    exact isClosed_le hc continuous_const

lemma normalizedSeed_hasCompactSupport {R : ℝ} (hR : 0 < R) (z : ℍ) :
    HasCompactSupport (normalizedSeed R z) := by
  convert (smoothSeed_hasCompactSupport hR z).mul_right
    (f' := fun _ => (∫ w, smoothSeed R z w ∂halfPlaneArea)⁻¹) using 1
  ext w
  simp only [normalizedSeed, Pi.mul_apply, div_eq_mul_inv]

/-- Local finiteness follows from actual compact transporters, including the center. -/
lemma normalizedSeed_gamma_locallyFinite (N : ℕ) {R : ℝ} (hR : 0 < R) (z : ℍ) :
    LocallyFinite (fun h : CongruenceSubgroup.Gamma N =>
      Function.support (fun w : ℍ => normalizedSeed R z (h • w))) := by
  exact (GraphInterpolation.locallyFinite_orbit_support (normalizedSeed R z)
    (normalizedSeed_hasCompactSupport hR z)).comp_injective Subtype.val_injective

/-- The finite real principal periodization is continuous without a finiteness premise. -/
lemma normalizedSeed_gamma_continuous (N : ℕ) {R : ℝ} (hR : 0 < R) (z : ℍ) :
    Continuous (fun w : ℍ => ∑ᶠ h : CongruenceSubgroup.Gamma N, normalizedSeed R z (h • w)) := by
  apply continuous_finsum _ (normalizedSeed_gamma_locallyFinite N hR z)
  intro h
  exact ((smoothSeed_continuous R z).div_const _).comp
    (Isometry.of_dist_eq (integral_dist_invariant h.val)).continuous

#print axioms normalizedSeed_gamma_locallyFinite
end Auxiliary.WeakSpectralSmoothing20261016
