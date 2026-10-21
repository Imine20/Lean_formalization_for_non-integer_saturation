import Nonescape
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory
open scoped Interval
namespace CuspHardy

noncomputable def rectangleIntegral (W a b : ℝ) (g : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z in (Icc 0 W) ×ˢ (Icc a b), g z ∂(volume.prod volume)

theorem rectangle_fubini (W a b : ℝ) (hW : 0 ≤ W) (hab : a ≤ b)
    (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g ((Icc 0 W) ×ˢ (Icc a b))) :
    rectangleIntegral W a b g = ∫ x in (0:ℝ)..W, ∫ y in a..b, g (x,y) := by
  unfold rectangleIntegral
  rw [setIntegral_prod g (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp only [intervalIntegral.integral_of_le hW, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]

theorem rectangle_fiber_integrable (W a b : ℝ) (hW : 0 ≤ W) (hab : a ≤ b)
    (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g ((Icc 0 W) ×ˢ (Icc a b))) :
    IntervalIntegrable (fun x => ∫ y in a..b, g (x,y)) volume 0 W := by
  have hi : Integrable g ((volume.restrict (Icc 0 W)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hj := hi.integral_prod_left
  have hk : IntegrableOn (fun x => ∫ y in a..b, g (x,y)) (Icc 0 W) volume := by
    change Integrable (fun x => ∫ y in a..b, g (x,y))
      (volume.restrict (Icc 0 W))
    simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] using hj
  exact ((uIcc_of_le hW).symm ▸ hk).intervalIntegrable

private theorem fiber_cont {W a b : ℝ} {g : ℝ×ℝ → ℝ}
    (hg : ContinuousOn g ((Icc 0 W) ×ˢ (Icc a b))) {x : ℝ} (hx : x ∈ Icc 0 W) :
    ContinuousOn (fun y => g (x,y)) (Icc a b) :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)

theorem rectangle_cutoff_tail (W Y B : ℝ) (hW : 0 ≤ W) (hY : 0 < Y) (hB : 2*Y ≤ B)
    (f v : ℝ×ℝ → ℝ)
    (hf : ContinuousOn f ((Icc 0 W) ×ˢ (Icc Y B)))
    (hv : ContinuousOn v ((Icc 0 W) ×ˢ (Icc Y B)))
    (hd : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc Y B, HasDerivAt (fun t => f (x,t)) (v (x,y)) y)
    (hz : ∀ x ∈ Icc 0 W, f (x,B) = 0) :
    rectangleIntegral W (2*Y) B (fun z => f z ^ 2/z.2^2) ≤
      8 * rectangleIntegral W Y B (fun z => v z ^ 2) +
      32*cutoffC^2 * rectangleIntegral W Y (2*Y) (fun z => f z ^ 2/z.2^2) := by
  have hYY : Y ≤ 2*Y := by linarith
  have hYB : Y ≤ B := hYY.trans hB
  have hm : ContinuousOn (fun z => f z^2/z.2^2) ((Icc 0 W) ×ˢ (Icc Y B)) :=
    (hf.pow 2).div (continuous_snd.continuousOn.pow 2)
      (fun z hz => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hY hz.2.1)))
  have hma := hm.mono (prod_mono_right (Icc_subset_Icc_right hB))
  have hmt := hm.mono (prod_mono_right (Icc_subset_Icc_left hYY))
  have he : ContinuousOn (fun z => v z ^ 2) ((Icc 0 W) ×ˢ (Icc Y B)) :=
    hv.pow 2
  have hei := rectangle_fiber_integrable W Y B hW hYB _ he
  have hmai := rectangle_fiber_integrable W Y (2*Y) hW hYY _ hma
  have hmti := rectangle_fiber_integrable W (2*Y) B hW hB _ hmt
  rw [rectangle_fubini W (2*Y) B hW hB _ hmt,
    rectangle_fubini W Y B hW hYB _ he, rectangle_fubini W Y (2*Y) hW hYY _ hma]
  have hh := intervalIntegral.integral_mono_on hW hmti
    ((hei.const_mul 8).add (hmai.const_mul (32*cutoffC^2))) (fun x hx =>
      cutoff_tail Y B hY hB (fun y => f (x,y)) (fun y => v (x,y))
        (hd x hx) (fiber_cont hv hx) (hz x hx))
  simpa only [intervalIntegral.integral_add (hei.const_mul 8) (hmai.const_mul _),
    intervalIntegral.integral_const_mul] using hh

theorem rectangle_add_vertical (W a b c : ℝ) (hW : 0 ≤ W) (hab : a ≤ b) (hbc : b ≤ c)
    (g : ℝ×ℝ → ℝ) (hg : ContinuousOn g ((Icc 0 W) ×ˢ (Icc a c))) :
    rectangleIntegral W a b g + rectangleIntegral W b c g = rectangleIntegral W a c g := by
  have hga := hg.mono (prod_mono_right (Icc_subset_Icc_right hbc))
  have hgb := hg.mono (prod_mono_right (Icc_subset_Icc_left hab))
  rw [rectangle_fubini W a b hW hab g hga, rectangle_fubini W b c hW hbc g hgb,
    rectangle_fubini W a c hW (hab.trans hbc) g hg,
    ← intervalIntegral.integral_add (rectangle_fiber_integrable W a b hW hab g hga)
      (rectangle_fiber_integrable W b c hW hbc g hgb)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hW] at hx
  dsimp only
  exact intervalIntegral.integral_add_adjacent_intervals
    ((fiber_cont hga hx).intervalIntegrable_of_Icc hab)
    ((fiber_cont hgb hx).intervalIntegrable_of_Icc hbc)

theorem rectangle_mono_vertical (W a b c d : ℝ) (hW : 0 ≤ W)
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (g : ℝ×ℝ → ℝ) (hg : ContinuousOn g ((Icc 0 W) ×ˢ (Icc c d)))
    (hn : ∀ z, 0 ≤ g z) : rectangleIntegral W a b g ≤ rectangleIntegral W c d g := by
  have hcd := hca.trans (hab.trans hbd)
  have hgab := hg.mono (prod_mono_right (Icc_subset_Icc hca hbd))
  rw [rectangle_fubini W a b hW hab g hgab, rectangle_fubini W c d hW hcd g hg]
  apply intervalIntegral.integral_mono_on hW
    (rectangle_fiber_integrable W a b hW hab g hgab)
    (rectangle_fiber_integrable W c d hW hcd g hg)
  intro x hx
  exact intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (fun y => hn (x,y)))
    ((fiber_cont hg hx).intervalIntegrable_of_Icc hcd)

theorem rectangle_vertical_nonescape (W a Y B : ℝ) (hW : 0 ≤ W)
    (ha : 0 < a) (haY : a ≤ Y) (hB : 2*Y ≤ B)
    (f v : ℝ×ℝ → ℝ)
    (hf : ContinuousOn f ((Icc 0 W) ×ˢ (Icc a B)))
    (hv : ContinuousOn v ((Icc 0 W) ×ˢ (Icc a B)))
    (hd : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc a B, HasDerivAt (fun t => f (x,t)) (v (x,y)) y)
    (hz : ∀ x ∈ Icc 0 W, f (x,B) = 0)
    (hsmall : rectangleIntegral W a B (fun z => v z^2) ≤
      rectangleIntegral W a B (fun z => f z^2/z.2^2)/16) :
    rectangleIntegral W a B (fun z => f z^2/z.2^2)/(2*(1+32*cutoffC^2)) ≤
      rectangleIntegral W a (2*Y) (fun z => f z^2/z.2^2) := by
  have hY : 0 < Y := lt_of_lt_of_le ha haY
  have hYY : Y ≤ 2*Y := by linarith
  have ha2 := haY.trans hYY
  have hm : ContinuousOn (fun z => f z^2/z.2^2) ((Icc 0 W) ×ˢ (Icc a B)) :=
    (hf.pow 2).div (continuous_snd.continuousOn.pow 2)
      (fun z hz => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ha hz.2.1)))
  have hsub : (Icc 0 W) ×ˢ (Icc Y B) ⊆ (Icc 0 W) ×ˢ (Icc a B) :=
    prod_mono_right (Icc_subset_Icc_left haY)
  have ht := rectangle_cutoff_tail W Y B hW hY hB f v (hf.mono hsub) (hv.mono hsub)
    (fun x hx y hy => hd x hx y ⟨haY.trans hy.1, hy.2⟩) hz
  have he := rectangle_mono_vertical W Y B a B hW haY (hYY.trans hB) le_rfl
    (fun z => v z^2) (hv.pow 2) (fun z => sq_nonneg _)
  have hmass := rectangle_mono_vertical W Y (2*Y) a (2*Y) hW haY hYY le_rfl
    (fun z => f z^2/z.2^2) (hm.mono (prod_mono_right (Icc_subset_Icc_right hB)))
    (fun z => div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 32*cutoffC^2 by positivity)
  have hsplit := rectangle_add_vertical W a (2*Y) B hW ha2 hB _ hm
  apply (div_le_iff₀ (show 0 < 2*(1+32*cutoffC^2) by positivity)).mpr
  nlinarith

end CuspHardy
#print axioms CuspHardy.rectangle_fubini
#print axioms CuspHardy.rectangle_fiber_integrable
#print axioms CuspHardy.rectangle_cutoff_tail

#print axioms CuspHardy.rectangle_vertical_nonescape
