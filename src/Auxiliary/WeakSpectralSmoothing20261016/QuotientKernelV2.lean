import Auxiliary.WeakSpectralSmoothing20261016.SeedMassV1
import InitialGap.PrincipalDeckMeasure

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalDeckMeasure20261016

lemma seed_mass_ambient (R : ℝ) (g : IntegralGroup) (z : ℍ) :
    (∫ w, smoothSeed R (g • z) w ∂halfPlaneArea) =
      ∫ w, smoothSeed R z w ∂halfPlaneArea := by
  have he : MeasurableEmbedding (fun w : ℍ => g • w) := by
    let e : ℍ ≃ᵐ ℍ :=
      { toEquiv := MulAction.toPerm g
        measurable_toFun := action_measurable g
        measurable_invFun := action_measurable g⁻¹ }
    exact e.measurableEmbedding
  rw [← (action_area_preserving g).integral_comp he]
  simp only [smoothSeed_invariant]

lemma normalizedSeed_invariant (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    normalizedSeed R (g • z) (g • w) = normalizedSeed R z w := by
  simp only [normalizedSeed, smoothSeed_invariant, seed_mass_ambient]

/-- Explicit normal-subgroup conjugation reindexes every principal element. -/
def gammaConjugation (N : ℕ) (g : IntegralGroup) :
    CongruenceSubgroup.Gamma N ≃ CongruenceSubgroup.Gamma N where
  toFun h := ⟨g * h.val * g⁻¹, (CongruenceSubgroup.Gamma_normal N).conj_mem h.val h.property g⟩
  invFun h := ⟨g⁻¹ * h.val * g, by
    simpa using (CongruenceSubgroup.Gamma_normal N).conj_mem h.val h.property g⁻¹⟩
  left_inv h := by apply Subtype.ext; simp [mul_assoc]
  right_inv h := by apply Subtype.ext; simp [mul_assoc]

lemma periodKernel_ambient (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (g : IntegralGroup) (z w : ℍ) :
    periodKernel N k (g • z) (g • w) = periodKernel N k z w := by
  unfold periodKernel
  calc
    _ = ∑' h : CongruenceSubgroup.Gamma N,
        k (g • z) ((gammaConjugation N g h) • (g • w)) :=
      ((gammaConjugation N g).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro h
      have he : (gammaConjugation N g h) • (g • w) = g • (h • w) := by
        change (g * h.val * g⁻¹) • (g • w) = g • (h.val • w)
        simp only [mul_smul, inv_smul_smul]
      rw [he, hk]

/-- Actual full ambient equivariance holds on both variables of the quotient kernel. -/
lemma automorphicKernel_ambient (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (g : IntegralGroup) (q r : PrincipalSurface N) :
    automorphicKernel N k hk (deckMap N g q) (deckMap N g r) =
      automorphicKernel N k hk q r := by
  induction q using Quotient.inductionOn with | h z =>
    induction r using Quotient.inductionOn with | h w =>
      exact periodKernel_ambient N k hk g z w

/-- A normalized concrete kernel on the ORIGINAL quotient and canonical measure. -/
def normalizedQuotientKernel (N : ℕ) (R : ℝ) :
    PrincipalSurface N → PrincipalSurface N → ℝ≥0∞ :=
  automorphicKernel N (fun z w => ENNReal.ofReal (normalizedSeed R z w))
    (fun g z w => congrArg ENNReal.ofReal (normalizedSeed_invariant R g z w))

lemma normalizedQuotientKernel_ambient (N : ℕ) (R : ℝ) (g : IntegralGroup)
    (q r : PrincipalSurface N) :
    normalizedQuotientKernel N R (deckMap N g q) (deckMap N g r) =
      normalizedQuotientKernel N R q r := automorphicKernel_ambient N _ _ g q r

lemma normalizedQuotientKernel_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) :
    (∫⁻ r, normalizedQuotientKernel N R q r ∂principalBundleMeasure N) = 1 := by
  induction q using Quotient.inductionOn with | h z =>
    have hm (w : ℍ) : Measurable (fun v => ENNReal.ofReal (normalizedSeed R w v)) :=
      ((smoothSeed_continuous R w).div_const _).measurable.ennreal_ofReal
    change (∫⁻ r, automorphicKernel N _ _ (principalProjection N z) r
      ∂principalBundleMeasure N) = 1
    rw [automorphicKernel_unfold N _ _ hm z]
    rw [← ofReal_integral_eq_lintegral_ofReal (normalizedSeed_integrable hR z)
      (Filter.Eventually.of_forall (normalizedSeed_nonneg hR z)), normalizedSeed_mass hR z]
    simp

#print axioms normalizedQuotientKernel_mass
#print axioms normalizedQuotientKernel_ambient
end Auxiliary.WeakSpectralSmoothing20261016
