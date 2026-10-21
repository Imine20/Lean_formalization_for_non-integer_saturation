import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
open Set Filter
open scoped Topology
namespace CuspHardy

private theorem transition_deriv_zero_left {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hx] with z hz
  exact Real.smoothTransition.zero_of_nonpos hz.le

private theorem transition_deriv_zero_right {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  exact Real.smoothTransition.one_of_one_le hz.le

theorem transition_bound_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hc.abs.continuousOn :
    ContinuousOn (fun x => |deriv Real.smoothTransition x|) (Icc (0:ℝ) 1))
  refine ⟨max K 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x < 0
  · rw [transition_deriv_zero_left h0, abs_zero]; exact le_max_right _ _
  by_cases h1 : 1 < x
  · rw [transition_deriv_zero_right h1, abs_zero]; exact le_max_right _ _
  exact (hK (mem_image_of_mem _ ⟨le_of_not_gt h0, le_of_not_gt h1⟩)).trans (le_max_left _ _)

noncomputable def cutoffC : ℝ := Classical.choose transition_bound_exists

theorem cutoffC_nonneg : 0 ≤ cutoffC := (Classical.choose_spec transition_bound_exists).1

theorem transition_bound (x : ℝ) : |deriv Real.smoothTransition x| ≤ cutoffC :=
  (Classical.choose_spec transition_bound_exists).2 x

noncomputable def psi (Y y : ℝ) : ℝ := Real.smoothTransition ((y - Y) / Y)

theorem psi_smooth (Y : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi Y) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const Y)

theorem psi_nonneg (Y y : ℝ) : 0 ≤ psi Y y := Real.smoothTransition.nonneg _
theorem psi_le_one (Y y : ℝ) : psi Y y ≤ 1 := Real.smoothTransition.le_one _

theorem psi_zero {Y y : ℝ} (hY : 0 < Y) (hy : y ≤ Y) : psi Y y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hY.le

theorem psi_one {Y y : ℝ} (hY : 0 < Y) (hy : 2 * Y ≤ y) : psi Y y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hY]; linarith

theorem psi_hasDeriv {Y : ℝ} (hY : 0 < Y) (y : ℝ) :
    HasDerivAt (psi Y) (deriv Real.smoothTransition ((y-Y)/Y) / Y) y := by
  change HasDerivAt (fun x : ℝ => Real.smoothTransition ((x - Y) / Y))
    (deriv Real.smoothTransition ((y - Y) / Y) / Y) y
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable_one ((y-Y)/Y)).hasDerivAt
  convert hd.comp y (((hasDerivAt_id y).sub_const Y).div_const Y) using 1 <;>
    first
    | rfl
    | simp only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul]

theorem psi_deriv_bound {Y : ℝ} (hY : 0 < Y) (y : ℝ) :
    |deriv (psi Y) y| ≤ cutoffC / Y := by
  rw [(psi_hasDeriv hY y).deriv, abs_div, abs_of_pos hY]
  exact div_le_div_of_nonneg_right (transition_bound _) hY.le

theorem psi_deriv_supported {Y y : ℝ} (hY : 0 < Y) (hy : y ∉ Icc Y (2*Y)) :
    deriv (psi Y) y = 0 := by
  rw [(psi_hasDeriv hY y).deriv]
  by_cases h : y < Y
  · rw [transition_deriv_zero_left (div_neg_of_neg_of_pos (sub_neg.mpr h) hY), zero_div]
  · have hh : 2*Y < y := lt_of_not_ge (fun hh => hy ⟨le_of_not_gt h, hh⟩)
    rw [transition_deriv_zero_right ((lt_div_iff₀ hY).mpr (by linarith)), zero_div]
end CuspHardy
#print axioms CuspHardy.transition_bound_exists
#print axioms CuspHardy.psi_deriv_bound
#print axioms CuspHardy.psi_deriv_supported
