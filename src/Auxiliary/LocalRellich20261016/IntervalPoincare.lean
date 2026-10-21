import Auxiliary.LocalRellich20261016.IntervalEnergy

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- Actual interval mean of a real function. -/
def intervalMean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, f t) / (b-a)

/-- A genuine C1 interval Poincare inequality, with no desired inequality as an input. -/
theorem interval_poincare (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, (f x - intervalMean f a b)^2) ≤
      (b-a)^2 * ∫ t in a..b, (deriv f t)^2 := by
  let m := b-a
  let E := ∫ t in a..b, (deriv f t)^2
  have hm : 0 < m := sub_pos.mpr hab
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hmass : (volume.restrict (Ioc a b)).real univ = m := by
    simp [Measure.real, Real.volume_Ioc, m, ENNReal.toReal_ofReal hm.le]
  have hmean : intervalMean f a b * m = ∫ t in a..b, f t :=
    div_mul_cancel₀ _ hm0
  have hpoint : ∀ x ∈ Icc a b, (f x - intervalMean f a b)^2 ≤ m * E := by
    intro x hx
    have hc : Continuous (fun y => f x - f y) := continuous_const.sub hf.continuous
    have hi : IntervalIntegrable (fun y => f x - f y) volume a b := hc.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => (f x - f y)^2) volume a b :=
      (hc.pow 2).intervalIntegrable _ _
    have hcs := integral_sq_le_mass_mul (volume.restrict (Ioc a b)) (fun y => f x - f y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hi2)
      (by rw [hmass]; exact hm)
    rw [hmass, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_of_le hab.le] at hcs
    have hbound : (∫ y in a..b, (f x - f y)^2) ≤ m * (m * E) := by
      have h := intervalIntegral.integral_mono_on hab.le hi2
        (intervalIntegrable_const : IntervalIntegrable (fun _ => m * E) volume a b)
        (fun y hy => by
          have ho := oscillation_sq_le_energy f hf hab.le hx hy
          change (f x - f y)^2 ≤ m * E
          nlinarith)
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
    have hid : (∫ y in a..b, f x - f y) = m * (f x - intervalMean f a b) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := f x)) (hf.continuous.intervalIntegrable a b),
        intervalIntegral.integral_const]
      change m * f x - (∫ y in a..b, f y) = _
      rw [← hmean]
      ring
    rw [hid] at hcs
    have hmul := mul_le_mul_of_nonneg_left hbound hm.le
    have hcancel : m^2 * (f x - intervalMean f a b)^2 ≤ m^2 * (m*E) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hcancel (sq_nonneg m)
    simpa [pow_ne_zero 2 hm0] using hdiv
  have hc : Continuous (fun x => (f x - intervalMean f a b)^2) :=
    (hf.continuous.sub continuous_const).pow 2
  have h := intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ => m*E) volume a b) hpoint
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  change (∫ x in a..b, (f x - intervalMean f a b)^2) ≤ m^2 * E
  nlinarith

end Auxiliary.LocalRellich20261016
