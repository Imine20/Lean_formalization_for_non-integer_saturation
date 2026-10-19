import Auxiliary.WeakSpectralSmoothing20261016.QuotientKernelV2
import InitialGap.AffineRadial

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalDeckMeasure20261016
open InitialGap.SphericalMultiplier20261016

lemma seed_mass_center (R : ℝ) (z : ℍ) :
    (∫ w, smoothSeed R z w ∂halfPlaneArea) =
      ∫ w, smoothSeed R I w ∂halfPlaneArea := by
  rw [← (affine_measurePreserving z).integral_comp
    (affineHomeomorph z).toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    have h := affine_pointPair z I w
    rw [affine_I] at h
    simp only [smoothSeed, h])

lemma normalizedSeed_symm (R : ℝ) (z w : ℍ) :
    normalizedSeed R z w = normalizedSeed R w z := by
  simp only [normalizedSeed, seed_mass_center, smoothSeed_symm R z w]

lemma periodKernel_symm (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (hs : ∀ z w, k z w = k w z) (z w : ℍ) :
    periodKernel N k z w = periodKernel N k w z := by
  have ht (h : CongruenceSubgroup.Gamma N) : k z (h • w) = k w (h⁻¹ • z) := by
    have hi := hk h⁻¹.val z (h • w)
    change k (h⁻¹ • z) (h⁻¹ • (h • w)) = k z (h • w) at hi
    rw [inv_smul_smul] at hi
    rw [← hi, hs]
  unfold periodKernel
  simp_rw [ht]
  exact (Equiv.inv (CongruenceSubgroup.Gamma N)).tsum_eq (fun h : CongruenceSubgroup.Gamma N => k w (h • z))

lemma normalizedQuotientKernel_symm (N : ℕ) (R : ℝ) (q r : PrincipalSurface N) :
    normalizedQuotientKernel N R q r = normalizedQuotientKernel N R r q := by
  induction q using Quotient.inductionOn with | h z =>
    induction r using Quotient.inductionOn with | h w =>
      exact periodKernel_symm N _
        (fun g v u => congrArg ENNReal.ofReal (normalizedSeed_invariant R g v u))
        (fun v u => congrArg ENNReal.ofReal (normalizedSeed_symm R v u)) z w

lemma normalizedQuotientKernel_column_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) :
    (∫⁻ r, normalizedQuotientKernel N R r q ∂principalBundleMeasure N) = 1 := by
  simp_rw [normalizedQuotientKernel_symm N R _ q]
  exact normalizedQuotientKernel_mass N hR q

#print axioms normalizedQuotientKernel_column_mass
end Auxiliary.WeakSpectralSmoothing20261016
