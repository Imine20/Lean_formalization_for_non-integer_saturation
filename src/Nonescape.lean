import Tail
open Set MeasureTheory
open scoped Interval
namespace CuspHardy

theorem vertical_nonescape (a Y B : ℝ) (ha : 0 < a) (haY : a ≤ Y) (hB : 2*Y ≤ B)
    (f v : ℝ → ℝ) (hd : ∀ y ∈ Icc a B, HasDerivAt f (v y) y)
    (hv : ContinuousOn v (Icc a B)) (hzero : f B = 0)
    (hsmall : (∫ y in a..B, v y ^ 2) ≤ (∫ y in a..B, f y ^ 2 / y ^ 2) / 16) :
    (∫ y in a..B, f y ^ 2 / y ^ 2) / (2 * (1 + 32 * cutoffC ^ 2)) ≤
      ∫ y in a..(2*Y), f y ^ 2 / y ^ 2 := by
  have hY : 0 < Y := lt_of_lt_of_le ha haY
  have hYY : Y ≤ 2*Y := by linarith
  have ha2 : a ≤ 2*Y := haY.trans hYY
  have haB : a ≤ B := ha2.trans hB
  have hYB : Y ≤ B := hYY.trans hB
  have hf : ContinuousOn f (Icc a B) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hm : ContinuousOn (fun y => f y^2/y^2) (Icc a B) :=
    (hf.pow 2).div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ha hy.1)))
  have he : ContinuousOn (fun y => v y^2) (Icc a B) := hv.pow 2
  have hma := (hm.mono (Icc_subset_Icc_right hB)).intervalIntegrable_of_Icc (μ := volume) ha2
  have hmt := (hm.mono (Icc_subset_Icc_left ha2)).intervalIntegrable_of_Icc (μ := volume) hB
  have hmi := hm.intervalIntegrable_of_Icc (μ := volume) haB
  have hei := he.intervalIntegrable_of_Icc (μ := volume) haB
  have ht := cutoff_tail Y B hY hB f v
    (fun y hy => hd y ⟨haY.trans hy.1, hy.2⟩)
    (hv.mono (Icc_subset_Icc_left haY)) hzero
  have hem : (∫ y in Y..B, v y^2) ≤ ∫ y in a..B, v y^2 :=
    intervalIntegral.integral_mono_interval haY hYB le_rfl
      (Filter.Eventually.of_forall (fun y => sq_nonneg (v y))) hei
  have hmm : (∫ y in Y..(2*Y), f y^2/y^2) ≤ ∫ y in a..(2*Y), f y^2/y^2 :=
    intervalIntegral.integral_mono_interval haY hYY le_rfl
      (Filter.Eventually.of_forall (fun y => div_nonneg (sq_nonneg (f y)) (sq_nonneg y))) hma
  have hmul := mul_le_mul_of_nonneg_left hmm (show 0 ≤ 32*cutoffC^2 by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hma hmt
  have hden : 0 < 2 * (1+32*cutoffC^2) := by positivity
  apply (div_le_iff₀ hden).mpr
  nlinarith

end CuspHardy
#print axioms CuspHardy.vertical_nonescape
