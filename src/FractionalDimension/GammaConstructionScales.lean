import FractionalDimension.BalancedSuffixPowers
import FractionalDimension.PhysicalCardinalityBounds
import FractionalDimension.TannerSubdivisionDistance
import FractionalDimension.ConcreteSeedAvailability

/-! Actual balanced original-Gamma sheet and side-length estimates. -/
namespace FractionalDimension.GammaConstructionScales
open CarrierGeometry CarrierRouter Subdivision KPLocalRows
open Filter
open scoped Classical

variable {lo hi : ℕ} {theta : ℝ}
variable (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
local notation "S" => (fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)

theorem balanced_length (m : ℕ) : (S m).length = BalancedScales.scale lo hi theta m :=
  balancedRatios_prod lo hi theta m

theorem balanced_sheet_card (ell m : ℕ) :
    Fintype.card (IntegralSheet ell (S m)) = (CongruenceDigits.branching ell)^m := by
  have h := sheet_card_from_encoding (S m).ratios
    (integralPrefixEncoding ell (S m).ratios.length)
  simpa only [IntegralSheet,balancedSubdivision,balancedRatios,List.length_ofFn] using h

theorem balanced_length_ge_index (m : ℕ) : m+1 ≤ (S m).length := by
  rw [balanced_length hlo horder hlodd hhodd]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [BalancedScales.scale_succ]
    have hf : 3 ≤ BalancedScales.factor lo hi theta m := by
      unfold BalancedScales.factor
      split <;> omega
    nlinarith

theorem balanced_length_tendsto : Tendsto (fun m => (S m).length) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hm.trans ((Nat.le_succ m).trans (balanced_length_ge_index hlo horder hlodd hhodd m))

theorem balanced_group_scale_comparison (ell : ℕ) (beta : ℝ)
    (hb : 2 < beta) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (hgrowth : BalancedScales.growth lo hi theta ^ (beta-2) = (CongruenceDigits.branching ell : ℝ)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ m : ℕ,
      a*((S m).length : ℝ)^(beta-2) ≤ (Fintype.card (IntegralSheet ell (S m)) : ℝ) ∧
      (Fintype.card (IntegralSheet ell (S m)) : ℝ) ≤ A*((S m).length : ℝ)^(beta-2) := by
  obtain ⟨a,A,ha,hA,hcomp⟩ := balanced_fine_count_comparison
    (show 0 < lo by omega) (show 0 < hi by omega) horder ht0 ht1
    (show 0 ≤ beta-2 by linarith) (CongruenceDigits.branching ell) hgrowth
  refine ⟨a,A,ha,hA,fun m => ?_⟩
  have hm := hcomp m 0 (Nat.zero_le m)
  rw [balanced_sheet_card hlo horder hlodd hhodd, Nat.cast_pow,balanced_length hlo horder hlodd hhodd]
  simpa only [suffixScale,List.drop_zero,balancedRatios_prod,Nat.sub_zero] using hm

end FractionalDimension.GammaConstructionScales
