import FractionalDimension.KPLowRankSparse

namespace FractionalDimension.KPLowRankQuantitative
open GKDistance GKLocalExistence KPLowRankIntersection KPLowRankExtension KPLowRankSparse
open KPDecompositionRectangle
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Heavy-line counting supplies the concrete complement-size bounds. -/
theorem light_complement_bound {K : Type*} [Fintype K] (w : K → ℕ) (s W : ℕ)
    (hw : (∑ k, w k) = W) (hW : W < (s+1)*(s+1)) :
    Nat.card {k // k ∉ {a | w a ≤ s}} ≤ s := by
  have h := heavy_count_le w {a | w a ≤ s} (s+1) (by
    intro k hk
    change ¬ w k ≤ s at hk
    omega)
  rw [hw] at h
  nlinarith

/-- Actual small-weight low-rank robust decomposition, with explicit uniform constant.
This theorem needs PropertyStar of the two actual codes, not an assumed rectangle. -/
theorem low_rank_decomposition
    (d : ℕ) (hd : 1 ≤ d)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hA : PropertyStar CA (256*d) d) (hB : PropertyStar CB (256*d) d)
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hr : Module.finrank F2 (colSpan x) ≤ 256*d)
    (hw : 16 * gridWeight x ≤ d*d) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c+r ∧
      (1 / 33554432 : ℝ) * (1024*d : ℕ) *
        ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight x := by
  classical
  let s := d/2
  let A : Set I := {i | weight (x i) ≤ s}
  let B : Set J := {j | weight (fun i => x i j) ≤ s}
  have hds : d ≤ 2*s+1 := by dsimp [s]; omega
  have hs : s+s ≤ d := by dsimp [s]; omega
  have hW : gridWeight x < (s+1)*(s+1) := by nlinarith
  have ha : Nat.card {i // i ∉ A} ≤ s := by
    apply light_complement_bound (fun i => weight (x i)) s (gridWeight x)
    · exact (gridWeight_eq_row_sum x).symm
    · exact hW
  have hb : Nat.card {j // j ∉ B} ≤ s :=
    light_complement_bound (fun j => weight (fun i => x i j)) s (gridWeight x) rfl hW
  have hz := light_rectangle_zero CA CB (256*d) d s hA hB A B
    (by omega) (by omega) x hx ((restriction_rank_le A B x).trans hr)
    (fun _ hi => hi) (fun _ hj => hj)
  have hdA : ∀ u ∈ CA, u ≠ 0 → d+1 ≤ weight u := by
    intro u hu hn
    have h := propertyStar_distance CA (256*d) d (by omega) hA u hu hn
    omega
  have hdB : ∀ u ∈ CB, u ≠ 0 → d+1 ≤ weight u := by
    intro u hu hn
    have h := propertyStar_distance CB (256*d) d (by omega) hB u hu hn
    omega
  have hiA := restriction_injective_of_distance CA A (d+1) hdA (by omega)
  have hiB := restriction_injective_of_distance CB B (d+1) hdB (by omega)
  obtain ⟨c,hc,r,hr',he,hq⟩ := zero_rectangle_quantitative CA CB A B hiA hiB x hx hz
    (s+1) (by intro i hi; change ¬ weight (x i) ≤ s at hi; omega)
    (by intro j hj; change ¬ weight (fun i => x i j) ≤ s at hj; omega)
  refine ⟨c,hc,r,hr',he,?_⟩
  have hscalar : (1 / 33554432 : ℝ) * (1024*d : ℕ) ≤ ((s+1 : ℕ) : ℝ)/2 := by
    have hh : (d : ℝ) ≤ 2*(s : ℝ)+1 := by exact_mod_cast hds
    push_cast
    nlinarith
  exact (mul_le_mul_of_nonneg_right hscalar (by positivity)).trans hq

end FractionalDimension.KPLowRankQuantitative
