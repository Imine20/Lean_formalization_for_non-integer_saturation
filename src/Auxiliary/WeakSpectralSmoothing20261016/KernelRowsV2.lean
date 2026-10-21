import Auxiliary.WeakSpectralSmoothing20261016.QuotientKernelV2
import InitialGap.FiniteRows

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalDeckMeasure20261016
open InitialGap.CanonicalUnfolding20261016

lemma ofReal_smoothSeed_le_cutoff {R : ℝ} (hR : 0 < R) (z w : ℍ) :
    ENNReal.ofReal (smoothSeed R z w) ≤ cutoffSeed R z w := by
  by_cases h : pointPair z w ≤ R
  · simpa [cutoffSeed, radialSeed, h] using ENNReal.ofReal_le_ofReal (smoothSeed_le_one R z w)
  · simp [smoothSeed_zero hR z w (le_of_lt (lt_of_not_ge h)), cutoffSeed, radialSeed, h]

lemma normalizedQuotientKernel_row_bound (N : ℕ) {R : ℝ} (hR : 0 < R)
    (z : ℍ) (q : PrincipalSurface N) :
    normalizedQuotientKernel N R (principalProjection N z) q ≤
      (rowBound N R z : ℝ≥0∞) * ENNReal.ofReal ((∫ w, smoothSeed R z w ∂halfPlaneArea)⁻¹) := by
  induction q using Quotient.inductionOn with | h w =>
    change (∑' h : CongruenceSubgroup.Gamma N, ENNReal.ofReal (normalizedSeed R z (h • w))) ≤ _
    calc
      _ = (∑' h : CongruenceSubgroup.Gamma N, ENNReal.ofReal (smoothSeed R z (h • w))) *
          ENNReal.ofReal ((∫ v, smoothSeed R z v ∂halfPlaneArea)⁻¹) := by
        simp only [normalizedSeed, div_eq_mul_inv,
          ENNReal.ofReal_mul (smoothSeed_nonneg R z _), ENNReal.tsum_mul_right]
      _ ≤ (periodKernel N (cutoffSeed R) z w) *
          ENNReal.ofReal ((∫ v, smoothSeed R z v ∂halfPlaneArea)⁻¹) := by
        exact mul_le_mul_left (ENNReal.tsum_le_tsum (fun h => ofReal_smoothSeed_le_cutoff hR z (h • w))) _
      _ ≤ _ := mul_le_mul_left (periodCutoff_le N hR.le z w) _

lemma normalizedQuotientKernel_ne_top (N : ℕ) {R : ℝ} (hR : 0 < R)
    (q r : PrincipalSurface N) : normalizedQuotientKernel N R q r ≠ ⊤ := by
  induction q using Quotient.inductionOn with | h z =>
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (normalizedQuotientKernel_row_bound N hR z r)

def kernelRow (N : ℕ) (R : ℝ) (q r : PrincipalSurface N) : ℝ :=
  (normalizedQuotientKernel N R q r).toReal

lemma kernelRow_measurable (N : ℕ) (R : ℝ) (q : PrincipalSurface N) :
    Measurable (kernelRow N R q) := by
  apply Measurable.ennreal_toReal
  apply automorphicKernel_section_measurable
  intro z
  exact ((smoothSeed_continuous R z).div_const _).measurable.ennreal_ofReal

lemma kernelRow_bounds (N : ℕ) {R : ℝ} (hR : 0 < R) (z : ℍ)
    (q : PrincipalSurface N) :
    0 ≤ kernelRow N R (principalProjection N z) q ∧
      kernelRow N R (principalProjection N z) q ≤
        (rowBound N R z : ℝ) * (∫ w, smoothSeed R z w ∂halfPlaneArea)⁻¹ := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hh := (ENNReal.toReal_le_toReal (normalizedQuotientKernel_ne_top N hR _ _)
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)).mpr
      (normalizedQuotientKernel_row_bound N hR z q)
  simpa only [kernelRow, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (seed_mass_pos hR z).le)] using hh

/-- Every evaluation row is a genuine element of the original canonical L2. -/
lemma kernelRow_memLp (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) (p : ℝ≥0∞) : MemLp (kernelRow N R q) p (principalBundleMeasure N) := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  induction q using Quotient.inductionOn with | h z =>
    exact memLp_of_bounded (Filter.Eventually.of_forall (kernelRow_bounds N hR z))
      (kernelRow_measurable N R _).aestronglyMeasurable p

lemma kernelRow_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) : (∫ r, kernelRow N R q r ∂principalBundleMeasure N) = 1 := by
  simp only [kernelRow]
  rw [integral_toReal]
  · rw [normalizedQuotientKernel_mass N hR q]
    simp
  · exact (automorphicKernel_section_measurable N _ _
      (fun z => ((smoothSeed_continuous R z).div_const _).measurable.ennreal_ofReal) q).aemeasurable
  · exact Filter.Eventually.of_forall (fun r => lt_top_iff_ne_top.mpr
      (normalizedQuotientKernel_ne_top N hR q r))

#print axioms kernelRow_memLp
#print axioms kernelRow_mass
end Auxiliary.WeakSpectralSmoothing20261016
