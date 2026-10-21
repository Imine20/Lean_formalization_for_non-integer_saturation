import Auxiliary.LocalRellich20261016.CoordinatePoincare
import Auxiliary.LocalRellich20261016.CellProjection
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

theorem continuous_dx (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (dx f) := by
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_dy (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (dy f) := by
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Jensen against the actual normalized integral, proved from integral Cauchy--Schwarz. -/
theorem mean_deviation_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (z : ℝ)
    (hi : Integrable (fun x => z - f x) μ)
    (hi2 : Integrable (fun x => (z - f x)^2) μ)
    (hf : Integrable f μ) (hm : 0 < μ.real univ) :
    (z - (∫ x, f x ∂μ) / μ.real univ)^2 ≤
      (∫ x, (z - f x)^2 ∂μ) / μ.real univ := by
  have h := integral_sq_le_mass_mul μ (fun x => z - f x) hi hi2 hm
  rw [integral_sub (integrable_const z) hf, integral_const] at h
  simp only [smul_eq_mul] at h
  apply (le_div_iff₀ hm).mpr
  have he : μ.real univ * z - (∫ x, f x ∂μ) =
      μ.real univ * (z - (∫ x, f x ∂μ) / μ.real univ) := by
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hm)]
  rw [he] at h
  have algebra : ∀ (m t e : ℝ), 0 < m → (m*t)^2 ≤ m*e → t^2*m ≤ e := by
    intro m t e hm h
    have hcancel : m * (t^2*m) ≤ m*e := by nlinarith only [h]
    have hdiv := div_le_div_of_nonneg_right hcancel hm.le
    simpa [ne_of_gt hm] using hdiv
  exact algebra _ _ _ hm h

/-- Continuity supplies every integrability hypothesis on an actual closed rectangle. -/
theorem continuous_rectangle_integrable (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (a b : ℝ × ℝ) : Integrable g (rectangleMeasure a b) :=
  hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end Auxiliary.LocalRellich20261016
