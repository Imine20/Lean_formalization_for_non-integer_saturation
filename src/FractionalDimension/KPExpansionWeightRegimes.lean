import FractionalDimension.KPLowRankQuantitative

namespace FractionalDimension.KPExpansionWeightRegimes
open GKDistance GKLocalExistence KPLowRankIntersection KPLowRankQuantitative

/-- Every actual sum-code word has a decomposition using at most all rows and columns. -/
theorem arbitrary_active_bound {I J : Type*} [Fintype I] [Fintype J]
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c+r ∧
      nonzeroCols c + nonzeroRows r ≤ Fintype.card J + Fintype.card I := by
  classical
  obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hx
  refine ⟨c,hc,r,hr,he.symm,?_⟩
  apply Nat.add_le_add
  · unfold nonzeroCols weight
    exact Finset.card_le_univ _
  · unfold nonzeroRows weight
    exact Finset.card_le_univ _

/-- Large-weight regime at the same explicit uniform rho as the low-rank theorem. -/
theorem large_weight_decomposition (d : ℕ)
    (CA CB : Submodule F2 (Fin (1024*d) → F2))
    (x : Fin (1024*d) → Fin (1024*d) → F2)
    (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hw : d*d ≤ 16 * gridWeight x) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c+r ∧
      (1 / 33554432 : ℝ) * (1024*d : ℕ) *
        ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight x := by
  obtain ⟨c,hc,r,hr,he,hb⟩ := arbitrary_active_bound CA CB x hx
  refine ⟨c,hc,r,hr,he,?_⟩
  have hb' : ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ 2048*(d : ℝ) := by
    have hh := (show ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤
      ((Fintype.card (Fin (1024*d)) + Fintype.card (Fin (1024*d)) : ℕ) : ℝ) by exact_mod_cast hb)
    norm_num at hh
    push_cast
    linarith
  have hw' : (d : ℝ)*(d : ℝ) ≤ 16*(gridWeight x : ℝ) := by exact_mod_cast hw
  have hn : (0 : ℝ) ≤ d := by positivity
  have hm := mul_le_mul_of_nonneg_left hb' hn
  push_cast at hm ⊢
  nlinarith

/-- Combination point for the independent high-rank result. The high-rank exclusion
is an explicit remaining condition, not an existence assertion about codes. -/
theorem productExpansion_of_high_rank_exclusion (d : ℕ) (hd : 1 ≤ d)
    (CA CB : Submodule F2 (Fin (1024*d) → F2))
    (hA : PropertyStar CA (256*d) d) (hB : PropertyStar CB (256*d) d)
    (hhigh : ∀ x ∈ colSpace CA ⊔ rowSpace CB,
      16 * gridWeight x ≤ d*d → Module.finrank F2 (colSpan x) ≤ 256*d) :
    ProductExpansion CA CB (1 / 33554432) (1024*d : ℕ) := by
  intro x hx
  by_cases hw : 16 * gridWeight x ≤ d*d
  · exact low_rank_decomposition d hd CA CB hA hB x hx (hhigh x hx hw) hw
  · exact large_weight_decomposition d CA CB x hx (by omega)

end FractionalDimension.KPExpansionWeightRegimes
