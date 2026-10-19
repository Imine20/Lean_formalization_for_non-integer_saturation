import GraphInterpolation.ConcreteRatioGeometryV1

/-!
# Actual smooth coefficients of the normalized original interpolation

SOURCE_ONLY_NOT_COMPILED. These coefficients use the actual wide seed,
actual full integral-group periodization and actual invariant ratio cutoff.
Their partition and graph expansion retain every integral matrix, including
the ineffective center. No derivative or energy bound is a premise.
-/
namespace GraphInterpolation.ConcreteCoefficientsV1
open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteCutoffGeometryV1
open GraphInterpolation.ConcreteRatioGeometryV1
open scoped MatrixGroups Manifold ContDiff BigOperators
noncomputable section

/-- The actual coefficient before any congruence level or graph function is chosen. -/
def coefficientY (Y : ℝ) (g : IntegralGroup) (z : ℍ) : ℝ :=
  ratioY Y z * (rhoY (2 * Y) (g • z) / periodize (rhoY (2 * Y)) z)

theorem coefficientY_nonneg (Y : ℝ) (g : IntegralGroup) (z : ℍ) :
    0 ≤ coefficientY Y g z := by
  exact mul_nonneg (ratioY_nonneg Y z)
    (div_nonneg (rhoY_mem_Icc (2 * Y) (g • z)).1 (pY_nonneg (2 * Y) z))

theorem coefficientY_support_subset (Y : ℝ) (g : IntegralGroup) :
    Function.support (coefficientY Y g) ⊆ Function.support (ratioY Y) := by
  intro z hz
  intro heq
  exact hz (by simp only [coefficientY, heq, zero_mul])

theorem coefficientY_tsupport_subset (Y : ℝ) (g : IntegralGroup) :
    tsupport (coefficientY Y g) ⊆ tsupport (ratioY Y) :=
  closure_mono (coefficientY_support_subset Y g)

/-- The zero-denominator branch is locally zero; no global positive-denominator premise is used. -/
theorem coefficientY_contMDiff (Y : ℝ) (hY : 4 ≤ Y) (g : IntegralGroup) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (coefficientY Y g) := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  intro z
  by_cases hd : periodize (rhoY (2 * Y)) z = 0
  · have hn : z ∉ tsupport (ratioY Y) :=
      fun hz => periodize_rho2Y_ne_zero_on_ratioY_tsupport Y hY z hz hd
    have he := notMem_tsupport_iff_eventuallyEq.mp hn
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp only [coefficientY, hw, Pi.zero_apply, zero_mul]
  · exact ((ratioY_contMDiff Y hY) z).mul
      ((((rhoY_contMDiff (2 * Y)).comp (smooth_integral_action g)) z).div₀
        ((pY_contMDiff (2 * Y) h2Y) z) hd)

/-- Even arbitrary integral-group coefficient data have actual finite pointwise weighted support. -/
theorem coefficientY_weighted_support_finite (Y : ℝ) (hY : 4 ≤ Y)
    (a : IntegralGroup → ℝ) (z : ℍ) :
    (Function.support (fun g => coefficientY Y g z * a g)).Finite := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  apply (finite_orbit_support (rhoY (2 * Y)) (rhoY_hasCompactSupport (2 * Y) h2Y) z).subset
  intro g hg
  have hc : coefficientY Y g z ≠ 0 := left_ne_zero_of_mul hg
  intro hr
  exact hc (by simp only [coefficientY, hr, zero_div, mul_zero])

/-- The coefficient partition is exactly the ACTUAL cutoff, including its zero locus. -/
theorem coefficientY_partition (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) :
    (∑ᶠ g : IntegralGroup, coefficientY Y g z) = ratioY Y z := by
  have he : (∑ᶠ g : IntegralGroup, coefficientY Y g z) =
      (ratioY Y z / periodize (rhoY (2 * Y)) z) * periodize (rhoY (2 * Y)) z := by
    calc
      _ = ∑ᶠ g : IntegralGroup,
          (ratioY Y z / periodize (rhoY (2 * Y)) z) * rhoY (2 * Y) (g • z) := by
        apply finsum_congr
        intro g
        unfold coefficientY
        ring
      _ = _ := (mul_finsum (fun g : IntegralGroup => rhoY (2 * Y) (g • z))
        (ratioY Y z / periodize (rhoY (2 * Y)) z)).symm
  rw [he]
  by_cases hp : ratioY Y z = 0
  · simp only [hp, zero_div, zero_mul]
  · have hd := periodize_rho2Y_ne_zero_on_ratioY_tsupport Y hY z (subset_closure hp)
    exact div_mul_cancel₀ _ hd

/-- Exact coefficient expansion of the original graph lift, with the full-group reduction unchanged. -/
theorem cutoffGraphLift_coefficientY (n : ℕ) (Y : ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z =
      ∑ᶠ g : IntegralGroup, coefficientY Y g z * f (originalReduction n g) := by
  symm
  calc
    _ = ∑ᶠ g : IntegralGroup, (ratioY Y z / periodize (rhoY (2 * Y)) z) *
        (rhoY (2 * Y) (g • z) * f (originalReduction n g)) := by
      apply finsum_congr
      intro g
      unfold coefficientY
      ring
    _ = (ratioY Y z / periodize (rhoY (2 * Y)) z) *
        graphNumerator n (rhoY (2 * Y)) f z :=
      (mul_finsum (fun g : IntegralGroup =>
        rhoY (2 * Y) (g • z) * f (originalReduction n g))
        (ratioY Y z / periodize (rhoY (2 * Y)) z)).symm
    _ = _ := by unfold cutoffGraphLift graphLift; ring

end
end GraphInterpolation.ConcreteCoefficientsV1
