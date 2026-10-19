import FractionalDimension.GKDirectionsJoint
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Row-support transport into the left Cayley graph, retaining both labels. -/
theorem directions_rows_degree (a : I → G) (t u : G → I → J → F2)
    (p : I ≃ I) (q : J ≃ J)
    (he : ∀ h i j, u (a i * h) (p i) (q j) = t h i j) (h : G) :
    (nonzeroRows (t h) : ℝ) ≤ leftAdj a
      (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h := by
  classical
  simp only [nonzeroRows, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, leftAdj]
  apply Finset.sum_le_sum
  intro i _
  by_cases hn : t h i = 0
  · simp [hn, indicator]; positivity
  · have hu : u (a i * h) ≠ 0 := by
      intro hz
      apply hn
      funext j
      rw [← he h i j, hz]
      rfl
    simp [hn, indicator, hu]

/-- Column-support transport into the right Cayley graph. -/
theorem directions_cols_degree (b : J → G) (t u : G → I → J → F2)
    (p : I ≃ I) (q : J ≃ J)
    (he : ∀ h i j, u (h * b j) (p i) (q j) = t h i j) (h : G) :
    (nonzeroCols (t h) : ℝ) ≤ rightAdj b
      (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h := by
  classical
  simp only [nonzeroCols, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, rightAdj]
  apply Finset.sum_le_sum
  intro j _
  by_cases hn : (fun i => t h i j) = 0
  · simp [hn, indicator]; positivity
  · have hu : u (h * b j) ≠ 0 := by
      intro hz
      apply hn
      funext i
      rw [← he h i j, hz]
      rfl
    simp [hn, indicator, hu]

/-- All targets are defined by actual nonzero source columns and cancellation. -/
noncomputable def directionsColumnTargets (s : G → J → G) (e : J ≃ J)
    (c r : G → I → J → F2) (rho Delta : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => ∃ j,
    (fun i => c (s h j) i (e j)) ≠ 0 ∧
    (nonzeroRows (r (s h j)) : ℝ) ≤ rho * Delta / 2)

noncomputable def directionsRowTargets (s : G → I → G) (e : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => ∃ i,
    r (s h i) (e i) ≠ 0 ∧ (nonzeroCols (c (s h i)) : ℝ) ≤ rho * Delta / 2)

/-- A proved column identity and a proved edge identity transport clustering. -/
theorem directions_column_cluster_transport
    (a : I → G) (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (ha : SpectralBound (leftAdj a) la)
    (c r t u : G → I → J → F2) (s : G → J → G) (e : J ≃ J)
    (p : I ≃ I) (q : J ≃ J)
    (hc : ∀ h, c h ∈ colSpace CA)
    (hv : ∀ h i j, (c (s h j) + r (s h j)) i (e j) = t h i j)
    (he : ∀ h i j, u (a i * h) (p i) (q j) = t h i j)
    (hsmall : (Fintype.card I : ℝ) * (Finset.univ.filter (fun g => u g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsColumnTargets s e c r rho Delta).card : ℝ) ≤
      4 * la^2 * (Finset.univ.filter (fun g => u g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  let T := directionsColumnTargets s e c r rho Delta
  have hdeg (h : G) (hh : h ∈ T) : rho * Delta / 2 ≤
      leftAdj a (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h := by
    obtain ⟨j,hj,hord⟩ := (Finset.mem_filter.mp hh).2
    have hs := global_ordinary_column_survives CA CB rho Delta H (mul_nonneg hr.le hd.le)
      (c (s h j)) (r (s h j)) (hc _) (e j) hj
    have hv' : (fun i => (c (s h j) + r (s h j)) i (e j)) = fun i => t h i j := by
      funext i; exact hv h i j
    rw [hv'] at hs
    have hw : (weight (fun i => t h i j) : ℝ) ≤ (nonzeroRows (t h) : ℝ) := by
      exact_mod_cast global_column_weight_le_rows (t h) j
    have hedge := directions_rows_degree a t u p q he h
    linarith
  apply global_left_high_degree a la (rho * Delta / 2) ha T
    (Finset.univ.filter (fun g => u g ≠ 0)) (by positivity)
  · calc
      _ = ∑ h ∈ T, rho * Delta / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ T, leftAdj a (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h :=
        Finset.sum_le_sum (fun h hh => hdeg h hh)
      _ = _ := by simp [indicator]
  · linarith

theorem directions_row_cluster_transport
    (b : J → G) (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hb : SpectralBound (rightAdj b) lb)
    (c r t u : G → I → J → F2) (s : G → I → G) (e : I ≃ I)
    (p : I ≃ I) (q : J ≃ J)
    (hc : ∀ h, r h ∈ rowSpace CB)
    (hv : ∀ h i j, (c (s h i) + r (s h i)) (e i) j = t h i j)
    (he : ∀ h i j, u (h * b j) (p i) (q j) = t h i j)
    (hsmall : (Fintype.card J : ℝ) * (Finset.univ.filter (fun g => u g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsRowTargets s e c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (Finset.univ.filter (fun g => u g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  let T := directionsRowTargets s e c r rho Delta
  have hdeg (h : G) (hh : h ∈ T) : rho * Delta / 2 ≤
      rightAdj b (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h := by
    obtain ⟨i,hi,hord⟩ := (Finset.mem_filter.mp hh).2
    have hs := directions_ordinary_row_survives CA CB rho Delta H (mul_nonneg hr.le hd.le)
      (c (s h i)) (r (s h i)) (hc _) (e i) hi
    have hv' : (c (s h i) + r (s h i)) (e i) = t h i := by
      funext j; exact hv h i j
    rw [hv'] at hs
    have hw : (weight (t h i) : ℝ) ≤ (nonzeroCols (t h) : ℝ) := by
      exact_mod_cast directions_row_weight_le_cols (t h) i
    have hedge := directions_cols_degree b t u p q he h
    linarith
  apply directions_right_high_degree b lb (rho * Delta / 2) hb T
    (Finset.univ.filter (fun g => u g ≠ 0)) (by positivity)
  · calc
      _ = ∑ h ∈ T, rho * Delta / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ T, rightAdj b (indicator (Finset.univ.filter (fun g => u g ≠ 0))) h :=
        Finset.sum_le_sum (fun h hh => hdeg h hh)
      _ = _ := by simp [indicator]
  · linarith
end
end FractionalDimension.GKDistance
