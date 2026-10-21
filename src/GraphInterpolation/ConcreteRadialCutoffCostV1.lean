import GraphInterpolation.ConcreteBumpSeedV1
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# A fixed constant for the actual one-dimensional radial cutoff cost

SOURCE_ONLY_NOT_COMPILED. The cutoff is exactly the actual bu from the
three-bump seed, not an assumed smooth cutoff or an abstract derivative bound.
Compact support and smoothness prove one fixed global derivative bound before
any scale is chosen. The final constant is consequently independent of every
Y, congruence level, graph datum, and later interpolation parameter.

The integral is the actual one-dimensional Lebesgue lintegral of the squared
ordinary derivative on (2Y,3Y). No hyperbolic-gradient, surface-measure,
principal-bundle, full HG energy, or graph-to-Dirichlet conclusion is asserted.
-/

namespace GraphInterpolation.ConcreteRadialCutoffCostV1

open Set MeasureTheory
open GraphInterpolation.ConcreteBumpSeedV1
open scoped ENNReal ContDiff

noncomputable section

/-- The actual radial profile, defined for every real scale using ordinary field division. -/
def psiY (Y : ℝ) (y : ℝ) : ℝ := bu (y / Y)

theorem psiY_contDiff (Y : ℝ) : ContDiff ℝ ∞ (psiY Y) := by
  exact bu.contDiff.comp (contDiff_id.div_const Y)

/-- The chain rule is valid even for scale zero under the ordinary total-division convention. -/
theorem psiY_hasDerivAt (Y y : ℝ) :
    HasDerivAt (psiY Y) (deriv (fun t : ℝ => bu t) (y / Y) / Y) y := by
  have hbu : ContDiff ℝ ∞ (fun t : ℝ => bu t) := bu.contDiff
  have hd : Differentiable ℝ (fun t : ℝ => bu t) := hbu.differentiable (by simp)
  have houter : HasDerivAt (fun t : ℝ => bu t)
      (deriv (fun t : ℝ => bu t) (y / Y)) (y / Y) := hd.differentiableAt.hasDerivAt
  have hinner : HasDerivAt (fun t : ℝ => t / Y) (1 / Y) y :=
    (hasDerivAt_id y).div_const Y
  change HasDerivAt (fun t : ℝ => bu (t / Y))
    (deriv (fun t : ℝ => bu t) (y / Y) / Y) y
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using houter.comp y hinner

theorem psiY_deriv (Y y : ℝ) :
    deriv (psiY Y) y = deriv (fun t : ℝ => bu t) (y / Y) / Y :=
  (psiY_hasDerivAt Y y).deriv

theorem psiY_deriv_zero_scale (y : ℝ) : deriv (psiY 0) y = 0 := by
  simp only [psiY_deriv, div_zero]

/-- The global bound is derived from the fixed actual bump, not provided as a certificate. -/
theorem exists_bu_derivative_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, abs (deriv (fun s : ℝ => bu s) t) ≤ K := by
  have hbu : ContDiff ℝ ∞ (fun t : ℝ => bu t) := bu.contDiff
  have hc : Continuous (deriv (fun t : ℝ => bu t)) := hbu.continuous_deriv (by simp)
  have hs : HasCompactSupport (fun t : ℝ => bu t) := bu.hasCompactSupport
  have hds : HasCompactSupport (deriv (fun t : ℝ => bu t)) := hs.deriv
  obtain ⟨K, hK⟩ := hds.exists_bound_of_continuous hc
  have hK0 : 0 ≤ K := (norm_nonneg (deriv (fun t : ℝ => bu t) 0)).trans (hK 0)
  refine ⟨K, hK0, ?_⟩
  intro t
  simpa only [Real.norm_eq_abs] using hK t

/-- One fixed D is selected before ALL scales. There is no input derivative or energy bound. -/
theorem exists_radial_dirichlet_constant :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℝ, 4 ≤ Y →
      (∫⁻ y in Ioo (2 * Y) (3 * Y),
        ENNReal.ofReal ((deriv (psiY Y) y) ^ 2) ∂volume) ≤ ENNReal.ofReal (D / Y) := by
  obtain ⟨K, hK0, hK⟩ := exists_bu_derivative_bound
  refine ⟨K ^ 2, sq_nonneg K, ?_⟩
  intro Y hY
  have hYpos : 0 < Y := by linarith
  have hpoint (y : ℝ) : (deriv (psiY Y) y) ^ 2 ≤ (K / Y) ^ 2 := by
    have hnorm : abs (deriv (psiY Y) y) ≤ K / Y := by
      rw [psiY_deriv, abs_div, abs_of_pos hYpos]
      exact div_le_div_of_nonneg_right (hK (y / Y)) hYpos.le
    have hsquare := (sq_le_sq₀ (abs_nonneg (deriv (psiY Y) y))
      (div_nonneg hK0 hYpos.le)).mpr hnorm
    simpa only [sq_abs] using hsquare
  have hlength : 3 * Y - 2 * Y = Y := by ring
  calc
    _ ≤ ∫⁻ _y in Ioo (2 * Y) (3 * Y), ENNReal.ofReal ((K / Y) ^ 2) ∂volume := by
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (hpoint y)
    _ = ENNReal.ofReal ((K / Y) ^ 2) * ENNReal.ofReal Y := by
      rw [setLIntegral_const, Real.volume_Ioo, hlength]
    _ = ENNReal.ofReal (K ^ 2 / Y) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg (K / Y))]
      congr 1
      field_simp [hYpos.ne']

/-- The same fixed constant also proves finiteness of every actual one-dimensional cost. -/
theorem exists_radial_dirichlet_constant_finite :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℝ, 4 ≤ Y →
      (∫⁻ y in Ioo (2 * Y) (3 * Y),
        ENNReal.ofReal ((deriv (psiY Y) y) ^ 2) ∂volume) ≤ ENNReal.ofReal (D / Y) ∧
      (∫⁻ y in Ioo (2 * Y) (3 * Y),
        ENNReal.ofReal ((deriv (psiY Y) y) ^ 2) ∂volume) < (∞ : ℝ≥0∞) := by
  obtain ⟨D, hD, hcost⟩ := exists_radial_dirichlet_constant
  refine ⟨D, hD, ?_⟩
  intro Y hY
  exact ⟨hcost Y hY, lt_of_le_of_lt (hcost Y hY) ENNReal.ofReal_lt_top⟩

end
end GraphInterpolation.ConcreteRadialCutoffCostV1
