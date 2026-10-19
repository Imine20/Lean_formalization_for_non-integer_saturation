import Auxiliary.WeakSpectralSmoothing20261016.JointKernelV5
import Auxiliary.WeakSpectralSmoothing20261016.CompactSeedV2

noncomputable section
open MeasureTheory UpperHalfPlane
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.SphericalMultiplier20261016 InitialGap.PrincipalLocalHomeomorphism20261016
open InitialGap.PrincipalProperAction20261016

lemma kernelRow_support_subset (N : ℕ) {R : ℝ} (hR : 0 < R) (z : ℍ) :
    Function.support (kernelRow N R (principalProjection N z)) ⊆
      principalProjection N '' cutoffRegion R z := by
  intro q hq
  induction q using Quotient.inductionOn with | h w =>
    have hex : ∃ h : CongruenceSubgroup.Gamma N, normalizedSeed R z (h • w) ≠ 0 := by
      by_contra hn
      push_neg at hn
      have hz : kernelRow N R (principalProjection N z) (principalProjection N w) = 0 := by
        rw [kernelRow_projection N hR z w]
        simp only [hn, finsum_zero]
      exact hq hz
    obtain ⟨h,hh⟩ := hex
    refine ⟨h • w, ?_, principalProjection_smul N h w⟩
    change pointPair z (h • w) ≤ R
    by_contra hn
    exact hh (normalizedSeed_zero hR z _ (le_of_lt (lt_of_not_ge hn)))

/-- Compact support on the original quotient, derived from actual radial geometry. -/
lemma kernelRow_hasCompactSupport (N : ℕ) {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) :
    HasCompactSupport (kernelRow N R q) := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  induction q using Quotient.inductionOn with | h z =>
    have hc := (cutoffRegion_isCompact hR.le z).image (principalProjection_openQuotient N).continuous
    apply hc.of_isClosed_subset isClosed_closure
    exact closure_minimal (kernelRow_support_subset N hR z) hc.isClosed

/-- One actual compact set contains every row support for nearby centers. -/
lemma kernelRow_support_uniform (N : ℕ) {R : ℝ} (hR : 0 < R) (z₀ : ℍ) :
    ∃ K : Set (PrincipalSurface N), IsCompact K ∧
      ∀ z : ℍ, dist z z₀ < 1 → Function.support (kernelRow N R (principalProjection N z)) ⊆ K := by
  refine ⟨principalProjection N '' Metric.closedBall z₀ (2*(R+1)+1),
    (isCompact_closedBall z₀ _).image (principalProjection_openQuotient N).continuous, ?_⟩
  intro z hz q hq
  obtain ⟨w,hw,he⟩ := kernelRow_support_subset N hR z hq
  refine ⟨w, ?_,he⟩
  have hd := InitialGap.RadialRows20261016.cutoff_dist_bound hR.le z w hw
  have ht := dist_triangle z₀ z w
  rw [dist_comm z₀ z] at ht
  change dist w z₀ ≤ _
  rw [dist_comm w z₀]
  linarith

#print axioms kernelRow_hasCompactSupport
#print axioms kernelRow_support_uniform
end Auxiliary.WeakSpectralSmoothing20261016
