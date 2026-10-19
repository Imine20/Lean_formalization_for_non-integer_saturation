import Auxiliary.LocalRellich20261016.CoordinateEnergy
import Auxiliary.LocalRellich20261016.IntervalPoincare

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- Horizontal slice variance with the actual horizontal fderiv component. -/
theorem horizontal_poincare (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a < b) (y : ℝ) :
    (∫ x in a..b, (f (x,y) - intervalMean (fun t => f (t,y)) a b)^2) ≤
      (b-a)^2 * ∫ x in a..b, (dx f (x,y))^2 := by
  have h := interval_poincare (fun t => f (t,y))
    (hf.comp (contDiff_id.prodMk contDiff_const)) hab
  simpa only [deriv_horizontal f hf] using h

/-- Vertical slice variance with the actual vertical fderiv component. -/
theorem vertical_poincare (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {c d : ℝ} (hcd : c < d) (x : ℝ) :
    (∫ y in c..d, (f (x,y) - intervalMean (fun t => f (x,t)) c d)^2) ≤
      (d-c)^2 * ∫ y in c..d, (dy f (x,y))^2 := by
  have h := interval_poincare (fun t => f (x,t))
    (hf.comp (contDiff_const.prodMk contDiff_id)) hcd
  simpa only [deriv_vertical f hf] using h

/-- A chart cutoff has BOTH the cutoff-times-gradient and derivative-of-cutoff terms. -/
theorem dx_cutoff (χ f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hχ : DifferentiableAt ℝ χ p) (hf : DifferentiableAt ℝ f p) :
    dx (fun q => χ q * f q) p = χ p * dx f p + f p * dx χ p := by
  simp [dx, fderiv_fun_mul hχ hf]

theorem dy_cutoff (χ f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hχ : DifferentiableAt ℝ χ p) (hf : DifferentiableAt ℝ f p) :
    dy (fun q => χ q * f q) p = χ p * dy f p + f p * dy χ p := by
  simp [dy, fderiv_fun_mul hχ hf]

/-- Pointwise cutoff energy estimate, explicitly preserving the derivative-of-cutoff energy. -/
theorem cutoff_energy (χ f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hχ : DifferentiableAt ℝ χ p) (hf : DifferentiableAt ℝ f p) :
    (dx (fun q => χ q * f q) p)^2 + (dy (fun q => χ q * f q) p)^2 ≤
      2 * (χ p)^2 * ((dx f p)^2 + (dy f p)^2) +
      2 * (f p)^2 * ((dx χ p)^2 + (dy χ p)^2) := by
  rw [dx_cutoff χ f p hχ hf, dy_cutoff χ f p hχ hf]
  nlinarith [sq_nonneg (χ p * dx f p - f p * dx χ p),
    sq_nonneg (χ p * dy f p - f p * dy χ p)]

end Auxiliary.LocalRellich20261016
