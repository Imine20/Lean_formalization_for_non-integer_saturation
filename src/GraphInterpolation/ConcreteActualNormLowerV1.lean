import GraphInterpolation.ConcreteHGMembershipV1
import GraphInterpolation.ConcreteNormLowerV1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.ENNReal.BigOperators

/-!
# Actual lower mass and original HG scalar norm

SOURCE_NOT_COMPILED. All seed, cutoff, measurability and L2 hypotheses in the
intermediate lower-patch theorem are instantiated by the actual construction.
The only datum restriction is central evenness, needed for reproduction under
the ineffective central pair. The original full finite group, modulus,
canonical bundle measure and central normalization are unchanged. The L2 norm
identity is proved from the original AE representative and L2 inner product;
no norm identity or lower-bound certificate is assumed. No energy comparison,
averaging estimate, or uniform spectral gap is asserted.
-/

namespace GraphInterpolation.ConcreteActualNormLowerV1

open UpperHalfPlane MeasureTheory
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalGradientHilbertForm20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioCuspV1 GraphInterpolation.ConcreteHGMembershipV1
open GraphInterpolation.ConcreteNormLowerV1
open scoped MatrixGroups ENNReal BigOperators

noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩

/-- No intermediate seed, support, cutoff or measurability condition is left as an input. -/
theorem actualCandidate_lower_lintegral (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) (heven : ∀ x, f (-x) = f x) :
    ENNReal.ofReal (1 / 48 : ℝ) * ∑ x, ENNReal.ofReal ((f x) ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal ((actualCandidate n Y f q) ^ 2)
        ∂principalBundleMeasure (3 ^ (n + 1)) := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  exact cutoffGraphCandidate_lower_lintegral n (rhoY (2 * Y)) (ratioY Y) f heven
    (ratioY_invariant Y) (fun z hz => ratioY_eq_one_on_lowerRectangle Y hY z hz)
    (fun z hz => rhoY_eq_one_on_lowerRectangle (2 * Y) h2Y z hz)
    (rhoY_support_subset_seedStrip (2 * Y) h2Y)
    (actualCandidate_measurable n Y hY f)

/-- The original scalar L2 norm is exactly the ordinary integral of the actual square. -/
theorem actualHilbert_scalar_norm_sq (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    ‖scalarInclusion _ (actualHilbert n Y hY f)‖ ^ 2 =
      ∫ q, (actualCandidate n Y f q) ^ 2 ∂principalBundleMeasure (3 ^ (n + 1)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actualHilbert_scalar_ae n Y hY f] with q hq
  rw [hq]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Actual MemLp2 discharges the integrability needed for the extended-integral identity. -/
theorem actualHilbert_scalar_lintegral (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    ENNReal.ofReal (‖scalarInclusion _ (actualHilbert n Y hY f)‖ ^ 2) =
      ∫⁻ q, ENNReal.ofReal ((actualCandidate n Y f q) ^ 2)
        ∂principalBundleMeasure (3 ^ (n + 1)) := by
  rw [actualHilbert_scalar_norm_sq]
  exact ofReal_integral_eq_lintegral_ofReal (actualCandidate_memLp n Y hY f).integrable_sq
    (ae_of_all _ (fun q => sq_nonneg (actualCandidate n Y f q)))

/-- The actual full finite sum bounds the original Hilbert scalar norm, with the exact1/48. -/
theorem actualHilbert_scalar_lower_ofReal (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) (heven : ∀ x, f (-x) = f x) :
    ENNReal.ofReal ((1 / 48 : ℝ) * ∑ x, (f x) ^ 2) ≤
      ENNReal.ofReal (‖scalarInclusion _ (actualHilbert n Y hY f)‖ ^ 2) := by
  have h := actualCandidate_lower_lintegral n Y hY f heven
  rw [← actualHilbert_scalar_lintegral n Y hY f] at h
  have hsum : ENNReal.ofReal (∑ x, (f x) ^ 2) = ∑ x, ENNReal.ofReal ((f x) ^ 2) :=
    ENNReal.ofReal_sum_of_nonneg (fun x _ => sq_nonneg (f x))
  rw [← hsum, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 48)] at h
  exact h

/-- A real-valued norm lower bound, not merely an extended-integral statement. -/
theorem actualHilbert_scalar_lower (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) (heven : ∀ x, f (-x) = f x) :
    (1 / 48 : ℝ) * ∑ x, (f x) ^ 2 ≤ ‖scalarInclusion _ (actualHilbert n Y hY f)‖ ^ 2 :=
  (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    (actualHilbert_scalar_lower_ofReal n Y hY f heven)

end
end GraphInterpolation.ConcreteActualNormLowerV1
