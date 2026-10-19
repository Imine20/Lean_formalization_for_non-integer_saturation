import Auxiliary.LocalRellich20261016.IntervalEnergy
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- Actual horizontal scalar derivative, not a freely supplied gradient. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1,0)
/-- Actual vertical scalar derivative. -/
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0,1)

theorem deriv_horizontal (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun t => f (t,y)) x = dx f (x,y) := by
  have hline : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hf.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt x hline).deriv

theorem deriv_vertical (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun t => f (x,t)) y = dy f (x,y) := by
  have hline : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hf.differentiable (by norm_num) (x,y)).hasFDerivAt.comp_hasDerivAt y hline).deriv

/-- Coordinate path estimate retaining both actual derivative components and both lengths. -/
theorem rectangle_pair_energy (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b c d x x' y y' : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b)
    (hy : y ∈ Icc c d) (hy' : y' ∈ Icc c d) :
    (f (x',y') - f (x,y))^2 ≤
      2 * (b-a) * (∫ t in a..b, (dx f (t,y))^2) +
      2 * (d-c) * (∫ t in c..d, (dy f (x',t))^2) := by
  have hh : ContDiff ℝ 1 (fun t => f (t,y)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hv : ContDiff ℝ 1 (fun t => f (x',t)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have h := oscillation_sq_le_energy (fun t => f (t,y)) hh hab hx hx'
  have v := oscillation_sq_le_energy (fun t => f (x',t)) hv hcd hy hy'
  simp only [deriv_horizontal f hf] at h
  simp only [deriv_vertical f hf] at v
  nlinarith [sq_nonneg ((f (x',y') - f (x',y)) - (f (x',y) - f (x,y)))]

end Auxiliary.LocalRellich20261016
