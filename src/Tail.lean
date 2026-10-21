import Hardy
import Cutoff
open Set MeasureTheory
open scoped Interval
namespace CuspHardy

theorem psi_annulus_bound {Y y : ℝ} (hY : 0 < Y) (hy : y ∈ Icc Y (2*Y)) :
    deriv (psi Y) y ^ 2 ≤ 4 * cutoffC ^ 2 / y ^ 2 := by
  have hypos : 0 < y := lt_of_lt_of_le hY hy.1
  have hb : |deriv (psi Y) y| ≤ 2 * cutoffC / y := by
    rw [le_div_iff₀ hypos]
    calc
      |deriv (psi Y) y| * y ≤ (cutoffC / Y) * (2*Y) :=
        mul_le_mul (psi_deriv_bound hY y) hy.2 hypos.le (div_nonneg cutoffC_nonneg hY.le)
      _ = 2 * cutoffC := by field_simp
  have hh := (sq_le_sq₀ (abs_nonneg (deriv (psi Y) y))
    (div_nonneg (mul_nonneg (by norm_num) cutoffC_nonneg) hypos.le)).mpr hb
  simpa [sq_abs, div_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num] using hh

theorem cutoff_tail (Y B : ℝ) (hY : 0 < Y) (hB : 2*Y ≤ B)
    (f v : ℝ → ℝ) (hd : ∀ y ∈ Icc Y B, HasDerivAt f (v y) y)
    (hv : ContinuousOn v (Icc Y B)) (hzero : f B = 0) :
    (∫ y in (2*Y)..B, f y ^ 2 / y ^ 2) ≤
      8 * (∫ y in Y..B, v y ^ 2) +
      32 * cutoffC ^ 2 * (∫ y in Y..(2*Y), f y ^ 2 / y ^ 2) := by
  have hYY : Y ≤ 2*Y := by linarith
  have hYB : Y ≤ B := hYY.trans hB
  have hf : ContinuousOn f (Icc Y B) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hp : Continuous (psi Y) := (psi_smooth Y).continuous
  have hpd : Continuous (deriv (psi Y)) := (psi_smooth Y).continuous_deriv (by simp)
  let w : ℝ → ℝ := fun y => deriv (psi Y) y * f y + psi Y y * v y
  have hw : ContinuousOn w (Icc Y B) := (hpd.continuousOn.mul hf).add (hp.continuousOn.mul hv)
  have hm : ContinuousOn (fun y => f y ^ 2 / y ^ 2) (Icc Y B) :=
    (hf.pow 2).div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hY hy.1)))
  have he := hv.pow 2
  have hw2 := hw.pow 2
  have hsubA : Icc Y (2*Y) ⊆ Icc Y B := Icc_subset_Icc_right hB
  have hsubT : Icc (2*Y) B ⊆ Icc Y B := Icc_subset_Icc_left hYY
  have hwi := hw2.intervalIntegrable_of_Icc (μ := volume) hYB
  have hei := he.intervalIntegrable_of_Icc (μ := volume) hYB
  have hmi := hm.intervalIntegrable_of_Icc (μ := volume) hYB
  have hwa := (hw2.mono hsubA).intervalIntegrable_of_Icc (μ := volume) hYY
  have hwt := (hw2.mono hsubT).intervalIntegrable_of_Icc (μ := volume) hB
  have hea := (he.mono hsubA).intervalIntegrable_of_Icc (μ := volume) hYY
  have het := (he.mono hsubT).intervalIntegrable_of_Icc (μ := volume) hB
  have hma := (hm.mono hsubA).intervalIntegrable_of_Icc (μ := volume) hYY
  have hmt := (hm.mono hsubT).intervalIntegrable_of_Icc (μ := volume) hB
  have hhardy := hardy Y B hY hYB (fun y => psi Y y * f y) w
    (fun y hy => ((psi_smooth Y).differentiable (by simp) y).hasDerivAt.mul (hd y hy))
    hw (by rw [psi_zero hY le_rfl, zero_mul]) (by rw [hzero, mul_zero])
  have hmass : (∫ y in (2*Y)..B, f y ^ 2 / y ^ 2) ≤
      ∫ y in Y..B, (psi Y y * f y) ^ 2 / y ^ 2 := by
    have hcm : ContinuousOn (fun y => (psi Y y * f y)^2/y^2) (Icc Y B) :=
      ((hp.continuousOn.mul hf).pow 2).div (continuousOn_id.pow 2)
        (fun y hy => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hY hy.1)))
    have hca := (hcm.mono hsubA).intervalIntegrable_of_Icc (μ := volume) hYY
    have hct := (hcm.mono hsubT).intervalIntegrable_of_Icc (μ := volume) hB
    have hEq : (∫ y in (2*Y)..B, (psi Y y * f y)^2/y^2) =
        ∫ y in (2*Y)..B, f y ^ 2 / y ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hB] at hy
      dsimp only
      rw [psi_one hY hy.1, one_mul]
    have hpos := intervalIntegral.integral_nonneg (μ := volume) hYY (fun y _ =>
      div_nonneg (sq_nonneg (psi Y y * f y)) (sq_nonneg y))
    rw [← intervalIntegral.integral_add_adjacent_intervals hca hct, hEq]
    linarith
  have hAnn : (∫ y in Y..(2*Y), w y ^ 2) ≤
      2 * (∫ y in Y..(2*Y), v y ^ 2) +
      8 * cutoffC ^ 2 * (∫ y in Y..(2*Y), f y ^ 2 / y ^ 2) := by
    have hmcomp := intervalIntegral.integral_mono_on hYY hwa
      ((hea.const_mul 2).add (hma.const_mul (8*cutoffC^2))) ?_
    · have hea2 := hea.const_mul 2
      simp only [Pi.pow_apply] at hea2 hmcomp
      rw [intervalIntegral.integral_add hea2 (hma.const_mul (8*cutoffC^2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmcomp
      exact hmcomp
    intro y hy
    have hpabs : (psi Y y)^2 ≤ 1 := by
      nlinarith [psi_nonneg Y y, psi_le_one Y y]
    have hvb := mul_le_mul_of_nonneg_right hpabs (sq_nonneg (v y))
    have hdb := mul_le_mul_of_nonneg_right (psi_annulus_bound hY hy) (sq_nonneg (f y))
    have hs := sq_nonneg (deriv (psi Y) y * f y - psi Y y * v y)
    dsimp [w]
    have hring : (4 * cutoffC^2/y^2)*f y^2 = 4*cutoffC^2*(f y^2/y^2) := by ring
    rw [hring] at hdb
    nlinarith
  have hTail : (∫ y in (2*Y)..B, w y ^ 2) ≤ 2 * ∫ y in (2*Y)..B, v y ^ 2 := by
    have htcomp := intervalIntegral.integral_mono_on_of_le_Ioo hB hwt (het.const_mul 2) ?_
    · simpa only [intervalIntegral.integral_const_mul, Pi.pow_apply] using htcomp
    intro y hy
    have hdz : deriv (psi Y) y = 0 := psi_deriv_supported hY (by simp only [mem_Icc, not_and_or]; exact Or.inr (not_le.mpr hy.1))
    dsimp [w]
    rw [hdz, psi_one hY hy.1.le]
    nlinarith [sq_nonneg (v y)]
  have hwsplit := intervalIntegral.integral_add_adjacent_intervals hwa hwt
  have hesplit := intervalIntegral.integral_add_adjacent_intervals hea het
  simp only [Pi.pow_apply] at hwsplit hesplit
  rw [← hwsplit] at hhardy
  linarith
end CuspHardy
#print axioms CuspHardy.cutoff_tail
