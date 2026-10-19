import FractionalDimension.GKCountingColumns
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

/-- Each ordinary active vertex contributes a genuine nonzero line. -/
theorem counting_ordinary_active_lines (z c r : G → I → J → F2)
    (he : ∀ g, z g = c g + r g) (E : Finset G) :
    (Finset.univ.filter (fun g => z g ≠ 0 ∧ g ∉ E)).card ≤
      (∑ g, if g ∉ E then nonzeroCols (c g) else 0) +
      (∑ g, if g ∉ E then nonzeroRows (r g) else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro g _
  by_cases hg : g ∈ E
  · simp [hg]
  · simp only [hg, not_false_eq_true, ite_true, and_true]
    split_ifs with hz
    · exact active_pos hz (he g)
    · exact Nat.zero_le _

/-- Deleting exceptional vertices loses at most their actual cardinality. -/
theorem counting_active_deletion (z : G → I → J → F2) (E : Finset G) :
    (Finset.univ.filter (fun g => z g ≠ 0)).card ≤
      (Finset.univ.filter (fun g => z g ≠ 0 ∧ g ∉ E)).card + E.card := by
  classical
  calc
    _ ≤ ((Finset.univ.filter (fun g => z g ≠ 0 ∧ g ∉ E)) ∪ E).card := by
      apply Finset.card_le_card
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      by_cases hE : g ∈ E
      · exact Finset.mem_union_right _ hE
      · exact Finset.mem_union_left _ (by simp [hg, hE])
    _ ≤ _ := Finset.card_union_le _ _

/-- The row/column dichotomy in LZ Lemma 8, obtained from actual local
support, without assuming a lower bound on the number of ordinary lines. -/
theorem counting_ordinary_line_dichotomy (z c r : G → I → J → F2)
    (he : ∀ g, z g = c g + r g) (E : Finset G) :
    (Finset.univ.filter (fun g => z g ≠ 0)).card ≤
        2 * (∑ g, if g ∉ E then nonzeroCols (c g) else 0) + E.card ∨
    (Finset.univ.filter (fun g => z g ≠ 0)).card ≤
        2 * (∑ g, if g ∉ E then nonzeroRows (r g) else 0) + E.card := by
  have h1 := counting_ordinary_active_lines z c r he E
  have h2 := counting_active_deletion z E
  omega
/-- Ordinary in the paper's stronger total-line sense implies the actual
cancelling-row threshold used by the clustering theorem. -/
theorem counting_nonexceptional_cancellation (c r : G → I → J → F2)
    (rho Delta alpha : ℝ) (hd : 0 ≤ Delta) (ha : alpha ≤ rho / 2) (g : G)
    (hg : g ∉ Finset.univ.filter (fun h => alpha * Delta ≤
      ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))) :
    (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 ∧
      (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 := by
  classical
  have ht : ((nonzeroCols (c g) + nonzeroRows (r g) : ℕ) : ℝ) < alpha * Delta := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hg
  push_cast at ht
  have hm := mul_le_mul_of_nonneg_right ha hd
  have hc : (0 : ℝ) ≤ nonzeroCols (c g) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ nonzeroRows (r g) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- The actual ordinary-column count is bounded by the cancellation mask,
so the row/column dichotomy can feed the proved clustering direction. -/
theorem counting_ordinary_columns_le_mask (c r : G → I → J → F2)
    (rho Delta alpha : ℝ) (hd : 0 ≤ Delta) (ha : alpha ≤ rho / 2) :
    let E := Finset.univ.filter (fun h => alpha * Delta ≤
      ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (∑ g, if g ∉ E then nonzeroCols (c g) else 0) ≤
      ∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 := by
  classical
  intro E
  apply Finset.sum_le_sum
  intro g _
  by_cases hg : g ∈ E
  · simp [hg]
  · have hr := (counting_nonexceptional_cancellation c r rho Delta alpha hd ha g hg).1
    simp [hg, hr]
end
end FractionalDimension.GKDistance
