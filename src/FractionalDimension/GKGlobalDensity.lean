import FractionalDimension.GKGlobalNorm
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

noncomputable def globalActive11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (w : Face G I J → F2) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => view11 a b invI invJ w h ≠ 0)

/-- Every supported physical face contributes an occurrence edge into the
opposite active set. No graph simplicity or endpoint injectivity is used. -/
theorem global_weight_le_active_degree (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (w : Face G I J → F2) (h : G) :
    (gridWeight (view00 w h) : ℝ) ≤
      leftAdj a (rightAdj b (indicator (globalActive11 a b invI invJ w))) h := by
  classical
  simp only [gridWeight, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, leftAdj, rightAdj]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hw : view00 w h i j = 0
  · simp [hw, indicator]; positivity
  · have ha : a i * h * b j ∈ globalActive11 a b invI invJ w := by
      simp only [globalActive11, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      have he := congrFun (congrFun hz (invI i)) (invJ j)
      apply hw
      simpa [view11, view00, mul_assoc] using he
    simp [hw, indicator, ← mul_assoc, ha]

/-- Support-based exceptional density (LZ Lemma 10, 00 to 11) with the honest
spectral parameters la,lb. The edge-density premise is derived, not supplied. -/
theorem global_exceptional_density00
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hm : ∀ h, MinimalDecomposition CA CB (view00 w h) (c h) (r h))
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J *
      (globalActive11 a b invI invJ w).card / Fintype.card G ≤ (alpha * rho * Delta^2) / 2) :
    let E : Finset G := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 * (globalActive11 a b invI invJ w).card /
      (alpha * rho * Delta^2)^2 := by
  classical
  intro E
  apply high_degree_set_bound a b la lb (alpha * rho * Delta^2) ha hb E
    (globalActive11 a b invI invJ w) (by positivity) _ hsmall
  have hdeg (h : G) (hh : h ∈ E) : alpha * rho * Delta^2 ≤
      leftAdj a (rightAdj b (indicator (globalActive11 a b invI invJ w))) h := by
    have hline : alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ) :=
      (Finset.mem_filter.mp hh).2
    have hrob := minimal_decomposition_robust H (mul_nonneg hr.le hd.le) _ _ _ (hm h)
    have hmul := mul_le_mul_of_nonneg_left hline (mul_nonneg hr.le hd.le)
    have hw := global_weight_le_active_degree a b invI invJ w h
    nlinarith
  unfold diagonalEdges
  calc
    _ = ∑ h ∈ E, alpha * rho * Delta^2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ h ∈ E, leftAdj a (rightAdj b (indicator (globalActive11 a b invI invJ w))) h :=
      Finset.sum_le_sum (fun h hh => hdeg h hh)
    _ = _ := by simp [indicator, Finset.sum_filter]
end
end FractionalDimension.GKDistance
