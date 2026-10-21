import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open Set MeasureTheory
open scoped Interval
namespace CuspHardy

theorem hardy (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u v : ℝ → ℝ) (hd : ∀ y ∈ Icc a b, HasDerivAt u (v y) y)
    (hv : ContinuousOn v (Icc a b)) (ua : u a = 0) (ub : u b = 0) :
    (∫ y in a..b, u y ^ 2 / y ^ 2) ≤ 4 * ∫ y in a..b, v y ^ 2 := by
  have hn : ∀ y ∈ Icc a b, y ≠ 0 := fun y hy => ne_of_gt (lt_of_lt_of_le ha hy.1)
  have hu : ContinuousOn u (Icc a b) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun y => u y / y) (Icc a b) :=
    hu.div continuousOn_id hn
  have hI : IntervalIntegrable (fun y => u y ^ 2 / y ^ 2) volume a b := by
    exact ((hu.pow 2).div (continuousOn_id.pow 2) (fun y hy => pow_ne_zero 2 (hn y hy))).intervalIntegrable_of_Icc hab
  have hJ : IntervalIntegrable (fun y => v y ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable_of_Icc hab
  have hK : IntervalIntegrable (fun y => (u y / y) * v y) volume a b :=
    (hw.mul hv).intervalIntegrable_of_Icc hab
  have hD : ∀ y ∈ uIcc a b, HasDerivAt (fun y => u y ^ 2 / y)
      (2 * ((u y / y) * v y) - u y ^ 2 / y ^ 2) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    convert ((hd y hy).pow 2).div (hasDerivAt_id y) (hn y hy) using 1 <;>
      first
      | rfl
      | (try simp only [Pi.pow_apply, Pi.div_apply, id_eq]) <;>
        field_simp [hn y hy] <;> ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hD ((hK.const_mul 2).sub hI)
  simp only [ua, ub, zero_pow (by decide : 2 ≠ 0), zero_div, sub_self] at hF
  rw [intervalIntegral.integral_sub (hK.const_mul 2) hI,
    intervalIntegral.integral_const_mul] at hF
  have hcomp := intervalIntegral.integral_mono_on hab (hK.const_mul 2)
    ((hI.const_mul (1/2 : ℝ)).add (hJ.const_mul 2)) (fun y hy => show
      2 * ((u y / y) * v y) ≤ (1/2 : ℝ) * (u y ^ 2 / y ^ 2) + 2 * v y ^ 2 by
        have hs := sq_nonneg (u y / y - 2 * v y)
        rw [← div_pow]
        nlinarith)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hI.const_mul (1/2 : ℝ)) (hJ.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcomp
  linarith

theorem hardy_deriv (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : ℝ → ℝ) (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ u y)
    (hv : ContinuousOn (deriv u) (Icc a b)) (ua : u a = 0) (ub : u b = 0) :
    (∫ y in a..b, u y ^ 2 / y ^ 2) ≤ 4 * ∫ y in a..b, deriv u y ^ 2 :=
  hardy a b ha hab u (deriv u) (fun y hy => (hd y hy).hasDerivAt) hv ua ub

end CuspHardy
#print axioms CuspHardy.hardy

#print axioms CuspHardy.hardy_deriv
