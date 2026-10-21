import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- Integral Cauchy--Schwarz against constants, derived by integrating an actual square. -/
theorem integral_sq_le_mass_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hm : 0 < μ.real univ) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  let m := μ.real univ
  let c := (∫ x, f x ∂μ) / m
  have hc : Integrable (fun _ : α => c ^ 2) μ := integrable_const _
  have hlin : Integrable (fun x => 2 * c * f x) μ := hf.const_mul _
  have hnonneg : 0 ≤ ∫ x, (f x ^ 2 - 2 * c * f x + c ^ 2) ∂μ :=
    integral_nonneg (fun x => by change 0 ≤ f x ^ 2 - 2 * c * f x + c ^ 2; nlinarith [sq_nonneg (f x - c)])
  have ha := integral_add (hf2.sub hlin) hc
  simp only [Pi.sub_apply] at ha
  rw [ha, integral_sub hf2 hlin, integral_const_mul, integral_const] at hnonneg
  simp only [smul_eq_mul] at hnonneg
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hcm : c * m = ∫ x, f x ∂μ := by dsimp [c]; exact div_mul_cancel₀ _ hm0
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + m * c ^ 2 at hnonneg
  rw [← hcm] at hnonneg ⊢
  change (c * m)^2 ≤ m * ∫ x, f x ^ 2 ∂μ
  nlinarith [mul_nonneg hm.le hnonneg]

/-- Endpoint oscillation of a genuine C1 real function, with actual derivative energy. -/
theorem endpoint_sq_le_energy (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a < b) :
    (f b - f a)^2 ≤ (b-a) * ∫ x in a..b, (deriv f x)^2 := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hi : IntervalIntegrable (deriv f) volume a b := hd.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (deriv f x)^2) volume a b :=
    (hd.pow 2).intervalIntegrable _ _
  have hm : (volume.restrict (Ioc a b)).real univ = b-a := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have h := integral_sq_le_mass_mul (volume.restrict (Ioc a b)) (deriv f)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi2)
    (by rw [hm]; linarith)
  rw [hm, ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_of_le hab.le] at h
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by norm_num) x) hi] at h
  exact h

/-- Two arbitrary points in an interval are controlled by the energy on the fixed interval. -/
theorem oscillation_sq_le_energy (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b x y : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f y - f x)^2 ≤ (b-a) * ∫ t in a..b, (deriv f t)^2 := by
  have hd := hf.continuous_deriv_one
  have hi : IntervalIntegrable (fun t => (deriv f t)^2) volume a b := (hd.pow 2).intervalIntegrable a b
  have he : 0 ≤ ∫ t in a..b, (deriv f t)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun t => sq_nonneg _)
  have ordered : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b → s < t →
      (f t - f s)^2 ≤ (b-a) * ∫ z in a..b, (deriv f z)^2 := by
    intro s t hs ht hst
    have hsmall := endpoint_sq_le_energy f hf hst
    have hmono := intervalIntegral.integral_mono_interval hs.1 hst.le ht.2
      (Filter.Eventually.of_forall (fun z => sq_nonneg (deriv f z))) hi
    calc
      (f t - f s)^2 ≤ (t-s) * ∫ z in s..t, (deriv f z)^2 := hsmall
      _ ≤ (t-s) * ∫ z in a..b, (deriv f z)^2 :=
        mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hst.le)
      _ ≤ (b-a) * ∫ z in a..b, (deriv f z)^2 := by
        apply mul_le_mul_of_nonneg_right _ he
        linarith [hs.1, ht.2]
  rcases lt_trichotomy x y with h | h | h
  · exact ordered hx hy h
  · subst y; simpa using mul_nonneg (sub_nonneg.mpr hab) he
  · have hrev := ordered hy hx h
    nlinarith

end Auxiliary.LocalRellich20261016
