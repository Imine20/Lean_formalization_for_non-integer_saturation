import GraphInterpolation.ConcreteRectangleMassV4
import GraphInterpolation.ConcreteFirstLemmasV2
import GraphInterpolation.ConcreteReproductionV3
import GraphInterpolation.SmoothCandidate

/-!
# Actual lower-mass estimate in the original principal surface bundle

SOURCE_NOT_COMPILED. Measurability and the pointwise reproduction hypotheses in
intermediate lemmas are explicit. No lower-norm, energy, spectral or geometric
certificate is assumed. The factor1/48 includes the actual central factor1/2
in principalBundleMeasure and the proved rectangle area1/24.
-/
namespace GraphInterpolation.ConcreteNormLowerV1
open Set MeasureTheory UpperHalfPlane
open InitialGap.AnalyticDensity20261016
open ConcreteRectangleV2 ConcreteRectangleMassV4 ConcreteFirstLemmasV2 ConcreteReproductionV3
open scoped MatrixGroups ENNReal BigOperators
noncomputable section

local instance modulusNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩

local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- The actual fixed rectangle is measurable. -/
theorem lowerRectangle_measurable : MeasurableSet lowerRectangle := by
  unfold lowerRectangle
  exact ((isOpen_lt UpperHalfPlane.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const))).measurableSet

/-- The original modular cell contains the whole lower patch, without a cover premise. -/
theorem lowerRectangle_subset_fd : lowerRectangle ⊆ ModularGroup.fd := by
  intro z hz
  change abs z.re < (1 / 8 : ℝ) ∧ 2 < z.im ∧ z.im < 3 at hz
  change 1 ≤ Complex.normSq (z : ℂ) ∧ abs z.re ≤ (1 : ℝ) / 2
  constructor
  · rw [Complex.normSq_apply]
    change 1 ≤ z.re * z.re + z.im * z.im
    nlinarith [sq_nonneg z.re]
  · linarith [hz.1]

/-- Every actual inverse bundle sheet contributes its constant lower-patch mass. -/
theorem principalBundle_lower_patch (N : ℕ) [NeZero N]
    (F : PrincipalSurface N → ℝ) (hF : Measurable F)
    (a : (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) → ℝ)
    (hrepro : ∀ c, ∀ z ∈ lowerRectangle, F (bundleMap N c.out z) = a c) :
    ENNReal.ofReal (1 / 48 : ℝ) * ∑ c, ENNReal.ofReal ((a c) ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal ((F q) ^ 2) ∂principalBundleMeasure N := by
  have hsq : Measurable (fun q => ENNReal.ofReal ((F q) ^ 2)) := by fun_prop
  rw [principalBundle_lintegral N _ hsq]
  have hpatch (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :
      ENNReal.ofReal ((a c) ^ 2) * ENNReal.ofReal (1 / 24 : ℝ) ≤
        ∫⁻ z in ModularGroup.fd,
          ENNReal.ofReal ((F (bundleMap N c.out z)) ^ 2) ∂halfPlaneArea := by
    calc
      _ = ∫⁻ z in lowerRectangle,
          ENNReal.ofReal ((F (bundleMap N c.out z)) ^ 2) ∂halfPlaneArea := by
        have heq : (∫⁻ z in lowerRectangle,
            ENNReal.ofReal ((F (bundleMap N c.out z)) ^ 2) ∂halfPlaneArea) =
              ∫⁻ _z in lowerRectangle, ENNReal.ofReal ((a c) ^ 2) ∂halfPlaneArea := by
          apply setLIntegral_congr_fun lowerRectangle_measurable
          intro z hz
          change ENNReal.ofReal ((F (bundleMap N c.out z)) ^ 2) =
            ENNReal.ofReal ((a c) ^ 2)
          rw [hrepro c z hz]
        rw [heq, setLIntegral_const, lowerRectangle_area]
      _ ≤ _ := lintegral_mono_set lowerRectangle_subset_fd
  have hcoeff : ENNReal.ofReal (1 / 48 : ℝ) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / 24 : ℝ) := by
    have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [← hh, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hcoeff]
  calc
    _ = (1 / 2 : ℝ≥0∞) *
        ∑ c, ENNReal.ofReal ((a c) ^ 2) * ENNReal.ofReal (1 / 24 : ℝ) := by
      rw [← Finset.sum_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hpatch c)) zero_le

/-- The actual quotient equivalence agrees with entrywise reduction of its chosen representative. -/
theorem originalQuotientEquiv_out (n : ℕ)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) :
    originalQuotientEquiv n c = originalReduction n c.out := by
  have h := congrArg (originalQuotientEquiv n) (Quotient.out_eq' c)
  simpa only [originalQuotientEquiv_mk] using h.symm

/-- Exact reindexing uses the full ambient quotient, with no projective or Gamma3 substitution. -/
theorem original_full_coset_sum (n : ℕ) (f : OriginalGroup n → ℝ) :
    (∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)),
      ENNReal.ofReal ((f (originalReduction n c.out)) ^ 2)) =
        ∑ x : OriginalGroup n, ENNReal.ofReal ((f x) ^ 2) := by
  have h := Equiv.sum_comp (originalQuotientEquiv n).toEquiv
    (fun x => ENNReal.ofReal ((f x) ^ 2))
  change (∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)),
    ENNReal.ofReal ((f (originalQuotientEquiv n c)) ^ 2)) =
      ∑ x : OriginalGroup n, ENNReal.ofReal ((f x) ^ 2) at h
  simpa only [originalQuotientEquiv_out] using h

/-- Actual normalized interpolation has this lower mass whenever the explicit seed
conditions and ordinary measurability hold. These conditions are still to be instantiated. -/
theorem graphCandidate_lower_lintegral (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (heven : ∀ x, f (-x) = f x)
    (hr : ∀ z ∈ lowerRectangle, rho z = 1)
    (hs : Function.support rho ⊆ seedStrip)
    (hF : Measurable (graphCandidate n rho f)) :
    ENNReal.ofReal (1 / 48 : ℝ) * ∑ x, ENNReal.ofReal ((f x) ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal ((graphCandidate n rho f q) ^ 2)
        ∂principalBundleMeasure (3 ^ (n + 1)) := by
  have h := principalBundle_lower_patch (3 ^ (n + 1)) (graphCandidate n rho f) hF
    (fun c => f (originalReduction n c.out))
    (fun c z hz => graphCandidate_bundleMap_reproduction n rho f heven c.out z hz (hr z hz) hs)
  rw [original_full_coset_sum] at h
  exact h

/-- An actual invariant cutoff equal to1 on the patch preserves precisely the same lower mass. -/
theorem cutoffGraphCandidate_lower_lintegral (n : ℕ) (rho phi : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (heven : ∀ x, f (-x) = f x)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (hphi : ∀ z ∈ lowerRectangle, phi z = 1)
    (hr : ∀ z ∈ lowerRectangle, rho z = 1)
    (hs : Function.support rho ⊆ seedStrip)
    (hF : Measurable (cutoffGraphCandidate n rho phi f hp)) :
    ENNReal.ofReal (1 / 48 : ℝ) * ∑ x, ENNReal.ofReal ((f x) ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal ((cutoffGraphCandidate n rho phi f hp q) ^ 2)
        ∂principalBundleMeasure (3 ^ (n + 1)) := by
  have h := principalBundle_lower_patch (3 ^ (n + 1))
    (cutoffGraphCandidate n rho phi f hp) hF
    (fun c => f (originalReduction n c.out)) (by
      intro c z hz
      change phi (c.out⁻¹ • z) * graphLift n rho f (c.out⁻¹ • z) = _
      rw [hp c.out⁻¹ z, hphi z hz, one_mul]
      exact graphLift_inverse_sheet_reproduction n rho f heven c.out z hz (hr z hz) hs)
  rw [original_full_coset_sum] at h
  exact h

end
end GraphInterpolation.ConcreteNormLowerV1
