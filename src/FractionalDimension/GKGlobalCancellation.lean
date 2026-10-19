import FractionalDimension.GKGlobalSelection
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {K : Type*} [Fintype K]

/-- Cancellation can only remove support already present in the other summand. -/
theorem global_weight_le_add (x y : K → F2) : weight x ≤ weight (x+y) + weight y := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases hx : x k = 0
  · simp [hx]
  · by_cases hy : y k = 0
    · simp [Pi.add_apply, hx, hy]
    · simp only [hx, hy, ne_eq, not_false_eq_true, ite_true]
      split_ifs <;> omega

end
section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem global_column_weight_le_rows (x : I → J → F2) (j : J) :
    weight (fun i => x i j) ≤ nonzeroRows x := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hz
  exact hi (congrFun hz j)

/-- A genuine nonzero CA column survives in at least rho*Delta minus the
number of cancelling rows. This is the local counting step in LZ Lemma 11. -/
theorem global_ordinary_column_survives
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta : ℝ) (H : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (c r : I → J → F2) (hc : c ∈ colSpace CA) (j : J)
    (hne : (fun i => c i j) ≠ 0) :
    rho * Delta ≤ (weight (fun i => (c+r) i j) : ℝ) + (nonzeroRows r : ℝ) := by
  have hd := factorA_distance H hpos j (fun i => c i j) (hc j) hne
  have hs := global_weight_le_add (fun i => c i j) (fun i => r i j)
  have hr := global_column_weight_le_rows r j
  have hnat : weight (fun i => c i j) ≤ weight (fun i => (c+r) i j) + nonzeroRows r := by
    exact hs.trans (Nat.add_le_add_left hr _)
  exact hd.trans (by exact_mod_cast hnat)
end
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

noncomputable def globalActive01 (b : J → G) (invJ : J ≃ J) (w : Face G I J → F2) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => view01 b invJ w h ≠ 0)

/-- Nonzero ordinary rows give actual collapsed A-edge occurrences, with the
inverse occurrence permutation accounted for in the endpoint formula. -/
theorem global_rows_le_active_degree (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (hi : ∀ i, a (invI i) = (a i)⁻¹)
    (w : Face G I J → F2) (h : G) :
    (nonzeroRows (view11 a b invI invJ w h) : ℝ) ≤
      leftAdj a (indicator (globalActive01 b invJ w)) h := by
  classical
  simp only [nonzeroRows, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, leftAdj]
  apply Finset.sum_le_sum
  intro i _
  by_cases hn : view11 a b invI invJ w h i = 0
  · simp [hn, indicator]; positivity
  · have he : a i = (a (invI.symm i))⁻¹ := by simpa using hi (invI.symm i)
    have ha : a i * h ∈ globalActive01 b invJ w := by
      simp only [globalActive01, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      apply hn
      funext j
      have hh := congrFun (congrFun hz (invI.symm i)) j
      simpa only [view11, view01, he, Pi.zero_apply] using hh
    simp [hn, indicator, ha]

/-- The single-Cayley graph high-degree estimate, derived using the already
proved honest mixing theorem with a one-occurrence identity right operator. -/
theorem global_left_high_degree (a : I → G) (la d : ℝ)
    (ha : SpectralBound (leftAdj a) la) (s t : Finset G) (hd : 0 < d)
    (hdeg : d * s.card ≤ ∑ g, indicator s g * leftAdj a (indicator t) g)
    (hsmall : (Fintype.card I : ℝ) * t.card / Fintype.card G ≤ d/2) :
    (s.card : ℝ) ≤ 4 * la^2 * t.card / d^2 := by
  have hb : SpectralBound (rightAdj (fun _ : Unit => (1 : G))) 1 := by
    refine ⟨by norm_num,?_⟩
    intro f hf
    simp [rightAdj, energy]
  have hid : rightAdj (fun _ : Unit => (1 : G)) (indicator t) = indicator t := by
    funext g; simp [rightAdj]
  have he := high_degree_set_bound a (fun _ : Unit => (1 : G)) la 1 d ha hb s t hd
    (by simpa only [diagonalEdges, hid] using hdeg) (by simpa using hsmall)
  simpa using he

/-- T consists of actual 11 vertices sharing a nonzero C0 column with an
ordinary 10 vertex. Repeated endpoints remain distinct column occurrences. -/
noncomputable def globalOrdinaryColumnTargets (b : J → G) (invJ : J ≃ J)
    (c10 r10 : G → I → J → F2) (rho Delta : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => ∃ j : J,
    (fun i => c10 (h * (b (invJ.symm j))⁻¹) i (invJ.symm j)) ≠ 0 ∧
    (nonzeroRows (r10 (h * (b (invJ.symm j))⁻¹)) : ℝ) ≤ rho * Delta / 2)

/-- LZ Lemma 11 for shared columns from 10 to 11, with explicit spectral
parameter. The support/cancellation degree estimate is fully proved here. -/
theorem global_ordinary_column_clustering
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (hi : ∀ i, a (invI i) = (a i)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (ha : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c10 r10 : G → I → J → F2)
    (hc : ∀ h, c10 h ∈ colSpace CA)
    (hw : ∀ h, view10 a invI w h = c10 h + r10 h)
    (hsmall : (Fintype.card I : ℝ) * (globalActive01 b invJ w).card / Fintype.card G ≤ rho * Delta / 4) :
    ((globalOrdinaryColumnTargets b invJ c10 r10 rho Delta).card : ℝ) ≤
      4 * la^2 * (globalActive01 b invJ w).card / (rho * Delta / 2)^2 := by
  classical
  let T := globalOrdinaryColumnTargets b invJ c10 r10 rho Delta
  have hdeg (h : G) (hh : h ∈ T) : rho * Delta / 2 ≤
      leftAdj a (indicator (globalActive01 b invJ w)) h := by
    obtain ⟨j,hj,hord⟩ := (Finset.mem_filter.mp hh).2
    have hs := global_ordinary_column_survives CA CB rho Delta H (mul_nonneg hr.le hd.le)
      (c10 (h * (b (invJ.symm j))⁻¹)) (r10 (h * (b (invJ.symm j))⁻¹)) (hc _) (invJ.symm j) hj
    have he : (fun i => (c10 (h * (b (invJ.symm j))⁻¹) + r10 (h * (b (invJ.symm j))⁻¹)) i (invJ.symm j)) =
        fun i => view11 a b invI invJ w h i j := by
      rw [← hw]
      funext i
      simp [view10, view11, mul_assoc]
    rw [he] at hs
    have hcol := global_column_weight_le_rows (view11 a b invI invJ w h) j
    have hcolR : (weight (fun i => view11 a b invI invJ w h i j) : ℝ) ≤
        (nonzeroRows (view11 a b invI invJ w h) : ℝ) := by exact_mod_cast hcol
    have hedge := global_rows_le_active_degree a b invI invJ hi w h
    linarith
  apply global_left_high_degree a la (rho * Delta / 2) ha T (globalActive01 b invJ w) (by positivity)
  · calc
      _ = ∑ h ∈ T, rho * Delta / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ T, leftAdj a (indicator (globalActive01 b invJ w)) h :=
        Finset.sum_le_sum (fun h hh => hdeg h hh)
      _ = _ := by simp [indicator]
  · linarith
end
end FractionalDimension.GKDistance
