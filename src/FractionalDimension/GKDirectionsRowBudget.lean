import FractionalDimension.GKDirectionsRows
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Mask whole source rows by the actual cancelling-column threshold. -/
noncomputable def directionsOrdinaryRows (c r : G → I → J → F2)
    (rho Delta : ℝ) : G → I → J → F2 := by
  classical
  exact fun g => if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then r g else 0

/-- Transport of labelled rows to their genuine 11 endpoints. -/
noncomputable def directionsTargetRows (a : I → G) (invI : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) : G → I → J → F2 :=
  fun h i j => directionsOrdinaryRows c r rho Delta
    ((a (invI.symm i))⁻¹ * h) (invI.symm i) j

/-- No occurrence is lost, even with repeated generator values. -/
theorem directions_row_occurrences (a : I → G) (invI : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) :
    (∑ h, nonzeroRows (directionsTargetRows a invI c r rho Delta h)) =
      ∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 := by
  classical
  have he := global_sum_weight_reindex
    (directionsOrdinaryRows c r rho Delta) invI.symm
    (fun i => Equiv.mulLeft (a (invI.symm i))⁻¹)
  change (∑ h, weight (directionsTargetRows a invI c r rho Delta h)) = _
  calc
    _ = ∑ g, weight (directionsOrdinaryRows c r rho Delta g) := he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases ho : (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2
      · simp [directionsOrdinaryRows, ho, nonzeroRows]
      · simp [directionsOrdinaryRows, ho, weight, show (fun _ : J => (0 : F2)) = 0 from rfl]

/-- The target set is exactly the support of the transported row count. -/
theorem directions_target_support (a : I → G) (invI : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) (h : G) :
    h ∈ directionsOrdinaryRowTargets a invI c r rho Delta ↔
      nonzeroRows (directionsTargetRows a invI c r rho Delta h) ≠ 0 := by
  classical
  simp only [directionsOrdinaryRowTargets, Finset.mem_filter, Finset.mem_univ, true_and,
    nonzeroRows, weight, Finset.card_ne_zero, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  have ht (i : I) : directionsTargetRows a invI c r rho Delta h i =
      if (nonzeroCols (c ((a (invI.symm i))⁻¹ * h)) : ℝ) ≤ rho * Delta / 2
      then r ((a (invI.symm i))⁻¹ * h) (invI.symm i) else 0 := by
    funext j
    dsimp [directionsTargetRows, directionsOrdinaryRows]
    split_ifs <;> rfl
  constructor
  · rintro ⟨i, hj, ho⟩
    refine ⟨i, ?_⟩
    simpa only [ht, if_pos ho] using hj
  · rintro ⟨i, hj⟩
    by_cases ho : (nonzeroCols (c ((a (invI.symm i))⁻¹ * h)) : ℝ) ≤ rho * Delta / 2
    · exact ⟨i, by simpa only [ht, if_pos ho] using hj, ho⟩
    · exfalso
      apply hj
      funext i
      simp [directionsTargetRows, directionsOrdinaryRows, ho]

/-- A target has at most one incoming occurrence per row label. -/
theorem directions_target_capacity (a : I → G) (invI : I ≃ I)
    (c r : G → I → J → F2) (rho Delta : ℝ) (h : G) :
    nonzeroRows (directionsTargetRows a invI c r rho Delta h) ≤ Fintype.card I := by
  classical
  unfold nonzeroRows weight
  exact Finset.card_le_univ _

/-- Masking cannot create rows absent from the physical R0 local view. -/
theorem directions_target_le_physical (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (c r : G → I → J → F2)
    (rho Delta : ℝ) (h : G) :
    nonzeroRows (directionsTargetRows a invI c r rho Delta h) ≤
      nonzeroRows (view11 a b invI invJ (global01 b invJ r) h) := by
  classical
  apply Finset.card_le_card
  intro i hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  intro hz
  apply hj
  funext j
  have he := congrFun hz j
  dsimp [directionsTargetRows, directionsOrdinaryRows]
  split_ifs
  · simpa [view11, global01, mul_assoc] using he
  · rfl

/-- Actual LZ incidence budget: ordinary source rows landing outside E
cost at most alpha*Delta per target; those landing in E cost at most |I|.
The local threshold is imposed on the actual physical R0 view. -/
theorem directions_row_budget (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (c r : G → I → J → F2)
    (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) (E : Finset G)
    (he : ∀ h, h ∉ E →
      (nonzeroRows (view11 a b invI invJ (global01 b invJ r) h) : ℝ) ≤ alpha * Delta) :
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsOrdinaryRowTargets a invI c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  rw [← directions_row_occurrences a invI c r rho Delta, Nat.cast_sum]
  let T := directionsOrdinaryRowTargets a invI c r rho Delta
  have ht : ∀ h, h ∉ T → nonzeroRows (directionsTargetRows a invI c r rho Delta h) = 0 := by
    intro h hh
    by_contra hn
    exact hh ((directions_target_support a invI c r rho Delta h).mpr hn)
  calc
    _ ≤ ∑ h, ((if h ∈ T then alpha * Delta else 0) +
        if h ∈ E then (Fintype.card I : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro h _
      by_cases hh : h ∈ E
      · have hc : (nonzeroRows (directionsTargetRows a invI c r rho Delta h) : ℝ) ≤ Fintype.card I := by
          exact_mod_cast directions_target_capacity a invI c r rho Delta h
        by_cases hT : h ∈ T
        · simpa [hh, hT] using hc.trans (le_add_of_nonneg_left hα)
        · simpa [hh, hT] using hc
      · have hc : (nonzeroRows (directionsTargetRows a invI c r rho Delta h) : ℝ) ≤ alpha * Delta :=
          le_trans (Nat.cast_le.mpr (directions_target_le_physical a b invI invJ c r rho Delta h)) (he h hh)
        by_cases hT : h ∈ T
        · simpa [hh, hT] using hc
        · simp [hh, hT, ht h hT]
    _ = _ := by simp [Finset.sum_add_distrib, T, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
end
end FractionalDimension.GKDistance
