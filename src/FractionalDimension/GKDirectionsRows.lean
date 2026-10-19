import FractionalDimension.GKDirectionsDensity
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem directions_row_weight_le_cols (x : I → J → F2) (i : I) :
    weight (x i) ≤ nonzeroCols x := by
  classical
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  intro hz
  exact hj (congrFun hz i)

theorem directions_ordinary_row_survives
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta : ℝ) (H : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (c r : I → J → F2) (hr : r ∈ rowSpace CB) (i : I) (hne : r i ≠ 0) :
    rho * Delta ≤ (weight ((c+r) i) : ℝ) + (nonzeroCols c : ℝ) := by
  have hd := factorB_distance H hpos i (r i) (hr i) hne
  have hs := global_weight_le_add (r i) (c i)
  have hc := directions_row_weight_le_cols c i
  have hn : weight (r i) ≤ weight ((c+r) i) + nonzeroCols c := by
    simpa [add_comm] using hs.trans (Nat.add_le_add_left hc _)
  exact hd.trans (by exact_mod_cast hn)
end
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

noncomputable def directionsActive10 (a : I → G) (p : I ≃ I)
    (w : Face G I J → F2) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => view10 a p w h ≠ 0)

theorem directions_cols_le_active_degree (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (w : Face G I J → F2) (h : G) :
    (nonzeroCols (view11 a b p q w h) : ℝ) ≤
      rightAdj b (indicator (directionsActive10 a p w)) h := by
  classical
  simp only [nonzeroCols, weight, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, rightAdj]
  apply Finset.sum_le_sum
  intro j _
  by_cases hn : (fun i => view11 a b p q w h i j) = 0
  · simp [hn, indicator]; positivity
  · have he : b j = (b (q.symm j))⁻¹ := by simpa using hj (q.symm j)
    have ha : h * b j ∈ directionsActive10 a p w := by
      simp only [directionsActive10, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      apply hn
      funext i
      have hh := congrFun (congrFun hz i) (q.symm j)
      simpa only [view11, view10, he, Pi.zero_apply, mul_assoc] using hh
    simp [hn, indicator, ha]

theorem directions_right_high_degree (b : J → G) (lb d : ℝ)
    (hb : SpectralBound (rightAdj b) lb) (s t : Finset G) (hd : 0 < d)
    (hdeg : d * s.card ≤ ∑ g, indicator s g * rightAdj b (indicator t) g)
    (hsmall : (Fintype.card J : ℝ) * t.card / Fintype.card G ≤ d/2) :
    (s.card : ℝ) ≤ 4 * lb^2 * t.card / d^2 := by
  have ha : SpectralBound (leftAdj (fun _ : Unit => (1 : G))) 1 := by
    refine ⟨by norm_num, ?_⟩
    intro f hf
    simp [leftAdj, energy]
  have hid : leftAdj (fun _ : Unit => (1 : G)) (rightAdj b (indicator t)) =
      rightAdj b (indicator t) := by funext g; simp [leftAdj]
  have he := high_degree_set_bound (fun _ : Unit => (1 : G)) b 1 lb d ha hb s t hd
    (by simpa only [diagonalEdges, hid] using hdeg) (by simpa using hsmall)
  simpa using he

/-- Actual 11 targets of ordinary rows at 01; labels remain distinct. -/
noncomputable def directionsOrdinaryRowTargets (a : I → G) (p : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter (fun h => ∃ i : I,
    r ((a (p.symm i))⁻¹ * h) (p.symm i) ≠ 0 ∧
    (nonzeroCols (c ((a (p.symm i))⁻¹ * h)) : ℝ) ≤ rho * Delta / 2)

/-- Shared-row clustering 01 to 11 uses the genuine right Cayley operator. -/
theorem directions_ordinary_row_clustering
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hb : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, r h ∈ rowSpace CB)
    (hw : ∀ h, view01 b q w h = c h + r h)
    (hsmall : (Fintype.card J : ℝ) * (directionsActive10 a p w).card / Fintype.card G ≤ rho * Delta / 4) :
    ((directionsOrdinaryRowTargets a p c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (directionsActive10 a p w).card / (rho * Delta / 2)^2 := by
  classical
  let T := directionsOrdinaryRowTargets a p c r rho Delta
  have hdeg (h : G) (hh : h ∈ T) : rho * Delta / 2 ≤
      rightAdj b (indicator (directionsActive10 a p w)) h := by
    obtain ⟨i, hi, hord⟩ := (Finset.mem_filter.mp hh).2
    have hs := directions_ordinary_row_survives CA CB rho Delta H (mul_nonneg hr.le hd.le)
      (c ((a (p.symm i))⁻¹ * h)) (r ((a (p.symm i))⁻¹ * h)) (hc _) (p.symm i) hi
    have he : (c ((a (p.symm i))⁻¹ * h) + r ((a (p.symm i))⁻¹ * h)) (p.symm i) =
        view11 a b p q w h i := by
      rw [← hw]
      funext j
      simp [view01, view11, mul_assoc]
    rw [he] at hs
    have hrow : (weight (view11 a b p q w h i) : ℝ) ≤
        (nonzeroCols (view11 a b p q w h) : ℝ) := by
      exact_mod_cast directions_row_weight_le_cols (view11 a b p q w h) i
    have hedge := directions_cols_le_active_degree a b p q hj w h
    linarith
  apply directions_right_high_degree b lb (rho * Delta / 2) hb T
    (directionsActive10 a p w) (by positivity)
  · calc
      _ = ∑ h ∈ T, rho * Delta / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ T, rightAdj b (indicator (directionsActive10 a p w)) h :=
        Finset.sum_le_sum (fun h hh => hdeg h hh)
      _ = _ := by simp [indicator]
  · linarith
end
end FractionalDimension.GKDistance
