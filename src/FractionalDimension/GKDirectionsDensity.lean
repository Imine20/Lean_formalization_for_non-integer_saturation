import FractionalDimension.GKCountingPigeonhole
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The four diagonal transports retain the two occurrence labels. -/
theorem directions_diagonal00 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J) (w : Face G I J → F2) (h : G) (i : I) (j : J) :
    view11 a b p q w (a i * h * b j) (p i) (q j) = view00 w h i j := by
  simp [view11, view00, mul_assoc]

theorem directions_diagonal11 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (w : Face G I J → F2) (h : G) (i : I) (j : J) :
    view00 w (a i * h * b j) (p.symm i) (q.symm j) = view11 a b p q w h i j := by
  have hai : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  simp [view11, view00, hai, hbj]

theorem directions_diagonal10 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J) (hi : ∀ i, a (p i) = (a i)⁻¹)
    (w : Face G I J → F2) (h : G) (i : I) (j : J) :
    view01 b q w (a i * h * b j) (p.symm i) (q j) = view10 a p w h i j := by
  have hai : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  simp [view01, view10, hai, mul_assoc]

theorem directions_diagonal01 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (w : Face G I J → F2) (h : G) (i : I) (j : J) :
    view10 a p w (a i * h * b j) (p i) (q.symm j) = view01 b q w h i j := by
  have hbj : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  simp [view10, view01, hbj, mul_assoc]

/-- A labelled support transport supplies the actual diagonal edge count. -/
theorem directions_weight_le_degree (a : I → G) (b : J → G)
    (z t : G → I → J → F2) (p : I ≃ I) (q : J ≃ J)
    (he : ∀ h i j, t (a i * h * b j) (p i) (q j) = z h i j) (h : G) :
    (gridWeight (z h) : ℝ) ≤ leftAdj a (rightAdj b
      (indicator (Finset.univ.filter (fun g => t g ≠ 0)))) h := by
  classical
  simp only [gridWeight, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, leftAdj, rightAdj]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hz : z h i j = 0
  · simp [hz, indicator]; positivity
  · have ht : t (a i * h * b j) ≠ 0 := by
      intro ht
      apply hz
      rw [← he h i j, ht]
      rfl
    simp [hz, indicator, ← mul_assoc, ht]

/-- Exceptional density from a proved occurrence transport, for either word. -/
theorem directions_exceptional_density (a : I → G) (b : J → G)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (z t c r : G → I → J → F2) (p : I ≃ I) (q : J ≃ J)
    (he : ∀ h i j, t (a i * h * b j) (p i) (q j) = z h i j)
    (hm : ∀ h, MinimalDecomposition CA CB (z h) (c h) (r h))
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J *
      (Finset.univ.filter (fun g => t g ≠ 0)).card / Fintype.card G ≤ alpha * rho * Delta^2 / 2) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 *
      (Finset.univ.filter (fun g => t g ≠ 0)).card / (alpha * rho * Delta^2)^2 := by
  classical
  intro E
  apply high_degree_set_bound a b la lb (alpha * rho * Delta^2) ha hb E
    (Finset.univ.filter (fun g => t g ≠ 0)) (by positivity) _ hsmall
  have hdeg (h : G) (hh : h ∈ E) : alpha * rho * Delta^2 ≤
      leftAdj a (rightAdj b (indicator (Finset.univ.filter (fun g => t g ≠ 0)))) h := by
    have hline := (Finset.mem_filter.mp hh).2
    have hrob := minimal_decomposition_robust H (mul_nonneg hr.le hd.le) _ _ _ (hm h)
    have hmul := mul_le_mul_of_nonneg_left hline (mul_nonneg hr.le hd.le)
    have hw := directions_weight_le_degree a b z t p q he h
    nlinarith
  unfold diagonalEdges
  calc
    _ = ∑ h ∈ E, alpha * rho * Delta^2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ h ∈ E, leftAdj a (rightAdj b (indicator
        (Finset.univ.filter (fun g => t g ≠ 0)))) h :=
      Finset.sum_le_sum (fun h hh => hdeg h hh)
    _ = _ := by simp [indicator, Finset.sum_filter]

/-- The actual 11-to-00 exceptional density, with no code permutation assumption. -/
theorem directions_exceptional_density11 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹)
    (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hm : ∀ h, MinimalDecomposition CA CB (view11 a b p q w h) (c h) (r h))
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J *
      (Finset.univ.filter (fun g => view00 w g ≠ 0)).card / Fintype.card G ≤ alpha * rho * Delta^2 / 2) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 *
      (Finset.univ.filter (fun g => view00 w g ≠ 0)).card / (alpha * rho * Delta^2)^2 := by
  classical
  exact directions_exceptional_density a b CA CB rho Delta alpha la lb H hr hd halpha ha hb
    (view11 a b p q w) (view00 w) c r p.symm q.symm
    (directions_diagonal11 a b p q hi hj w) hm hsmall

/-- The actual 10-to-01 exceptional density, with no code permutation assumption. -/
theorem directions_exceptional_density10 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hm : ∀ h, MinimalDecomposition CA CB (view10 a p w h) (c h) (r h))
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J *
      (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card / Fintype.card G ≤ alpha * rho * Delta^2 / 2) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 *
      (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card / (alpha * rho * Delta^2)^2 := by
  classical
  exact directions_exceptional_density a b CA CB rho Delta alpha la lb H hr hd halpha ha hb
    (view10 a p w) (view01 b q w) c r p.symm q
    (directions_diagonal10 a b p q hi w) hm hsmall

/-- The actual 01-to-10 exceptional density, with no code permutation assumption. -/
theorem directions_exceptional_density01 (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J)
    (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hm : ∀ h, MinimalDecomposition CA CB (view01 b q w h) (c h) (r h))
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J *
      (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card / Fintype.card G ≤ alpha * rho * Delta^2 / 2) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 *
      (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card / (alpha * rho * Delta^2)^2 := by
  classical
  exact directions_exceptional_density a b CA CB rho Delta alpha la lb H hr hd halpha ha hb
    (view01 b q w) (view10 a p w) c r p q.symm
    (directions_diagonal01 a b p q hj w) hm hsmall
end
end FractionalDimension.GKDistance
