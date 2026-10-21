import FractionalDimension.GKDirectionsOrientations
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Lossless labelled column incidence for arbitrary endpoint equivalences. -/
theorem directions_column_incidence
    (s : J → G ≃ G) (e : J ≃ J)
    (c r ct rt : G → I → J → F2) (rho Delta alpha : ℝ)
    (hα : 0 ≤ alpha * Delta)
    (he : ∀ h i j, ct h i j = c (s j h) i (e j)) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsColumnTargets (fun h k => s k h) e c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro E
  let m := countingOrdinaryColumns c r rho Delta
  let f : G → I → J → F2 := fun h i j => m (s j h) i (e j)
  let T := directionsColumnTargets (fun h k => s k h) e c r rho Delta
  have hocc : (∑ h, nonzeroCols (f h)) =
      ∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 := by
    have hh := global_sum_weight_reindex (fun g j i => m g i j) e s
    change (∑ h, weight (fun j i => f h i j)) = _
    calc
      _ = ∑ g, weight ((fun j i => m g i j)) := hh
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases ho : (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2
        · simp [m, countingOrdinaryColumns, ho, nonzeroCols]
        · simp [m, countingOrdinaryColumns, ho, nonzeroCols, weight, show (fun _ : I => (0 : F2)) = 0 from rfl]
  have hcap (h : G) : nonzeroCols (f h) ≤ Fintype.card J := Finset.card_le_univ _
  have hphys (h : G) : nonzeroCols (f h) ≤ nonzeroCols (ct h) := by
    apply Finset.card_le_card
    intro j hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hz
    apply hk
    funext i
    have hh := congrFun hz i
    dsimp [f, m, countingOrdinaryColumns]
    split_ifs
    · simpa only [he, Pi.zero_apply] using hh
    · rfl
  have hzero (h : G) (ht : h ∉ T) : nonzeroCols (f h) = 0 := by
    by_contra hn
    apply ht
    simp only [T, directionsColumnTargets, Finset.mem_filter, Finset.mem_univ, true_and]
    have hx : ∃ k, (fun i => f h i k) ≠ 0 := by
      simpa only [nonzeroCols, weight, Finset.card_ne_zero, Finset.Nonempty,
        Finset.mem_filter, Finset.mem_univ, true_and] using hn
    obtain ⟨k,hk⟩ := hx
    by_cases ho : (nonzeroRows (r (s k h)) : ℝ) ≤ rho * Delta / 2
    · refine ⟨k, ?_, ho⟩
      intro hz
      apply hk
      funext i
      simpa [f, m, countingOrdinaryColumns, ho] using congrFun hz i
    · exfalso
      apply hk
      funext i
      simp [f, m, countingOrdinaryColumns, ho]
  rw [← hocc, Nat.cast_sum]
  calc
    _ ≤ ∑ h, ((if h ∈ T then alpha * Delta else 0) +
        if h ∈ E then (Fintype.card J : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro h _
      by_cases hh : h ∈ E
      · have hc : (nonzeroCols (f h) : ℝ) ≤ Fintype.card J := by exact_mod_cast hcap h
        by_cases ht : h ∈ T
        · simpa [hh, ht] using hc.trans (le_add_of_nonneg_left hα)
        · simpa [hh, ht] using hc
      · have hn : ¬ alpha * Delta ≤
            ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ) := by simpa [E] using hh
        have hp : (nonzeroCols (ct h) : ℝ) ≤
            ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right (nonzeroCols (ct h)) (nonzeroRows (rt h))
        have hc : (nonzeroCols (f h) : ℝ) ≤ alpha * Delta :=
          (Nat.cast_le.mpr (hphys h)).trans (hp.trans (lt_of_not_ge hn).le)
        by_cases ht : h ∈ T
        · simpa [hh, ht] using hc
        · simp [hh, ht, hzero h ht]
    _ = _ := by simp [Finset.sum_add_distrib, T, Finset.sum_const, nsmul_eq_mul]; ring

/-- Lossless labelled row incidence for arbitrary endpoint equivalences. -/
theorem directions_row_incidence
    (s : I → G ≃ G) (e : I ≃ I)
    (c r ct rt : G → I → J → F2) (rho Delta alpha : ℝ)
    (hα : 0 ≤ alpha * Delta)
    (he : ∀ h i j, rt h i j = r (s i h) (e i) j) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsRowTargets (fun h k => s k h) e c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro E
  let m := directionsOrdinaryRows c r rho Delta
  let f : G → I → J → F2 := fun h i j => m (s i h) (e i) j
  let T := directionsRowTargets (fun h k => s k h) e c r rho Delta
  have hocc : (∑ h, nonzeroRows (f h)) =
      ∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 := by
    have hh := global_sum_weight_reindex m e s
    change (∑ h, weight (f h)) = _
    calc
      _ = ∑ g, weight (m g) := hh
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases ho : (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2
        · simp [m, directionsOrdinaryRows, ho, nonzeroRows]
        · simp [m, directionsOrdinaryRows, ho, nonzeroRows, weight]
  have hcap (h : G) : nonzeroRows (f h) ≤ Fintype.card I := Finset.card_le_univ _
  have hphys (h : G) : nonzeroRows (f h) ≤ nonzeroRows (rt h) := by
    apply Finset.card_le_card
    intro i hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hz
    apply hk
    funext j
    have hh := congrFun hz j
    dsimp [f, m, directionsOrdinaryRows]
    split_ifs
    · simpa only [he, Pi.zero_apply] using hh
    · rfl
  have hzero (h : G) (ht : h ∉ T) : nonzeroRows (f h) = 0 := by
    by_contra hn
    apply ht
    simp only [T, directionsRowTargets, Finset.mem_filter, Finset.mem_univ, true_and]
    have hx : ∃ k, f h k ≠ 0 := by
      simpa only [nonzeroRows, weight, Finset.card_ne_zero, Finset.Nonempty,
        Finset.mem_filter, Finset.mem_univ, true_and] using hn
    obtain ⟨k,hk⟩ := hx
    by_cases ho : (nonzeroCols (c (s k h)) : ℝ) ≤ rho * Delta / 2
    · refine ⟨k, ?_, ho⟩
      intro hz
      apply hk
      funext j
      simp [f, m, directionsOrdinaryRows, ho, hz]
    · exfalso
      apply hk
      funext j
      simp [f, m, directionsOrdinaryRows, ho]
  rw [← hocc, Nat.cast_sum]
  calc
    _ ≤ ∑ h, ((if h ∈ T then alpha * Delta else 0) +
        if h ∈ E then (Fintype.card I : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro h _
      by_cases hh : h ∈ E
      · have hc : (nonzeroRows (f h) : ℝ) ≤ Fintype.card I := by exact_mod_cast hcap h
        by_cases ht : h ∈ T
        · simpa [hh, ht] using hc.trans (le_add_of_nonneg_left hα)
        · simpa [hh, ht] using hc
      · have hn : ¬ alpha * Delta ≤
            ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ) := by simpa [E] using hh
        have hp : (nonzeroRows (rt h) : ℝ) ≤
            ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left (nonzeroRows (rt h)) (nonzeroCols (ct h))
        have hc : (nonzeroRows (f h) : ℝ) ≤ alpha * Delta :=
          (Nat.cast_le.mpr (hphys h)).trans (hp.trans (lt_of_not_ge hn).le)
        by_cases ht : h ∈ T
        · simpa [hh, ht] using hc
        · simp [hh, ht, hzero h ht]
    _ = _ := by simp [Finset.sum_add_distrib, T, Finset.sum_const, nsmul_eq_mul]; ring
end
end FractionalDimension.GKDistance
