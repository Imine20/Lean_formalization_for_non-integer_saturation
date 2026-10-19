import FractionalDimension.GKGlobalCross
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Mask whole source columns by the actual cancelling-row threshold. -/
noncomputable def countingOrdinaryColumns (c r : G → I → J → F2)
    (rho Delta : ℝ) : G → I → J → F2 := by
  classical
  exact fun g => if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then c g else 0

/-- Transport of labelled columns to their genuine 11 endpoints. -/
noncomputable def countingTargetColumns (b : J → G) (invJ : J ≃ J)
    (c r : G → I → J → F2) (rho Delta : ℝ) : G → I → J → F2 :=
  fun h i j => countingOrdinaryColumns c r rho Delta
    (h * (b (invJ.symm j))⁻¹) i (invJ.symm j)

/-- No occurrence is lost, even with repeated generator values. -/
theorem counting_column_occurrences (b : J → G) (invJ : J ≃ J)
    (c r : G → I → J → F2) (rho Delta : ℝ) :
    (∑ h, nonzeroCols (countingTargetColumns b invJ c r rho Delta h)) =
      ∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 := by
  classical
  have he := global_sum_weight_reindex
    (fun g j i => countingOrdinaryColumns c r rho Delta g i j) invJ.symm
    (fun j => Equiv.mulRight (b (invJ.symm j))⁻¹)
  change (∑ h, weight (fun j i => countingTargetColumns b invJ c r rho Delta h i j)) = _
  calc
    _ = ∑ g, weight (fun j i => countingOrdinaryColumns c r rho Delta g i j) := he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases ho : (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2
      · simp [countingOrdinaryColumns, ho, nonzeroCols]
      · simp [countingOrdinaryColumns, ho, weight, show (fun _ : I => (0 : F2)) = 0 from rfl]

/-- The target set is exactly the support of the transported column count. -/
theorem counting_target_support (b : J → G) (invJ : J ≃ J)
    (c r : G → I → J → F2) (rho Delta : ℝ) (h : G) :
    h ∈ globalOrdinaryColumnTargets b invJ c r rho Delta ↔
      nonzeroCols (countingTargetColumns b invJ c r rho Delta h) ≠ 0 := by
  classical
  simp only [globalOrdinaryColumnTargets, Finset.mem_filter, Finset.mem_univ, true_and,
    nonzeroCols, weight, Finset.card_ne_zero, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, ho⟩
    refine ⟨j, ?_⟩
    simpa [countingTargetColumns, countingOrdinaryColumns, ho] using hj
  · rintro ⟨j, hj⟩
    by_cases ho : (nonzeroRows (r (h * (b (invJ.symm j))⁻¹)) : ℝ) ≤ rho * Delta / 2
    · exact ⟨j, by simpa [countingTargetColumns, countingOrdinaryColumns, ho] using hj, ho⟩
    · exfalso
      apply hj
      funext i
      simp [countingTargetColumns, countingOrdinaryColumns, ho]

/-- A target has at most one incoming occurrence per column label. -/
theorem counting_target_capacity (b : J → G) (invJ : J ≃ J)
    (c r : G → I → J → F2) (rho Delta : ℝ) (h : G) :
    nonzeroCols (countingTargetColumns b invJ c r rho Delta h) ≤ Fintype.card J := by
  classical
  unfold nonzeroCols weight
  exact Finset.card_le_univ _

/-- Masking cannot create columns absent from the physical C0 local view. -/
theorem counting_target_le_physical (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (c r : G → I → J → F2)
    (rho Delta : ℝ) (h : G) :
    nonzeroCols (countingTargetColumns b invJ c r rho Delta h) ≤
      nonzeroCols (view11 a b invI invJ (global10 a invI c) h) := by
  classical
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  intro hz
  apply hj
  funext i
  have he := congrFun hz i
  dsimp [countingTargetColumns, countingOrdinaryColumns]
  split_ifs
  · simpa [view11, global10, mul_assoc] using he
  · rfl

/-- Actual LZ incidence budget: ordinary source columns landing outside E
cost at most alpha*Delta per target; those landing in E cost at most |J|.
The local threshold is imposed on the actual physical C0 view. -/
theorem counting_column_budget (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (c r : G → I → J → F2)
    (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) (E : Finset G)
    (he : ∀ h, h ∉ E →
      (nonzeroCols (view11 a b invI invJ (global10 a invI c) h) : ℝ) ≤ alpha * Delta) :
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (globalOrdinaryColumnTargets b invJ c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  rw [← counting_column_occurrences b invJ c r rho Delta, Nat.cast_sum]
  let T := globalOrdinaryColumnTargets b invJ c r rho Delta
  have ht : ∀ h, h ∉ T → nonzeroCols (countingTargetColumns b invJ c r rho Delta h) = 0 := by
    intro h hh
    by_contra hn
    exact hh ((counting_target_support b invJ c r rho Delta h).mpr hn)
  calc
    _ ≤ ∑ h, ((if h ∈ T then alpha * Delta else 0) +
        if h ∈ E then (Fintype.card J : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro h _
      by_cases hh : h ∈ E
      · have hc : (nonzeroCols (countingTargetColumns b invJ c r rho Delta h) : ℝ) ≤ Fintype.card J := by
          exact_mod_cast counting_target_capacity b invJ c r rho Delta h
        by_cases hT : h ∈ T
        · simpa [hh, hT] using hc.trans (le_add_of_nonneg_left hα)
        · simpa [hh, hT] using hc
      · have hc : (nonzeroCols (countingTargetColumns b invJ c r rho Delta h) : ℝ) ≤ alpha * Delta :=
          le_trans (Nat.cast_le.mpr (counting_target_le_physical a b invI invJ c r rho Delta h)) (he h hh)
        by_cases hT : h ∈ T
        · simpa [hh, hT] using hc
        · simp [hh, hT, ht h hT]
    _ = _ := by simp [Finset.sum_add_distrib, T, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
/-- The incidence budget combined with proved support/cancellation clustering.
Only the exceptional-target term remains for this orientation. -/
theorem counting_clustered_column_budget
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (hi : ∀ i, a (invI i) = (a i)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta alpha la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hα : 0 ≤ alpha)
    (ha : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, c h ∈ colSpace CA)
    (hw : ∀ h, view10 a invI w h = c h + r h)
    (hsmall : (Fintype.card I : ℝ) * (globalActive01 b invJ w).card /
      Fintype.card G ≤ rho * Delta / 4) :
    let E := Finset.univ.filter (fun h => alpha * Delta ≤
      (nonzeroCols (view11 a b invI invJ (global10 a invI c) h) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (4 * la^2 * (globalActive01 b invJ w).card / (rho * Delta / 2)^2) +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro E
  have hb := counting_column_budget a b invI invJ c r rho Delta alpha
    (mul_nonneg hα hd.le) E (by
      intro h hh
      have hn : ¬ alpha * Delta ≤
          (nonzeroCols (view11 a b invI invJ (global10 a invI c) h) : ℝ) := by
        simpa [E] using hh
      exact (lt_of_not_ge hn).le)
  have ht := global_ordinary_column_clustering a b invI invJ hi CA CB rho Delta la H hr hd ha
    w c r hc hw hsmall
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht (mul_nonneg hα hd.le)) _)

/-- Explicit numerical LZ coefficient, without a graph-simplicity assumption. -/
theorem counting_clustering_coefficient (rho Delta la A : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (hA : 0 ≤ A) (hl : la^2 ≤ 4 * Delta) :
    4 * la^2 * A / (rho * Delta / 2)^2 ≤ 64 / (rho^2 * Delta) * A := by
  have hp : 0 < (rho * Delta / 2)^2 := by positivity
  apply (div_le_iff₀ hp).mpr
  have he : 64 / (rho^2 * Delta) * A * (rho * Delta / 2)^2 = 16 * Delta * A := by
    field_simp
    <;> ring
  rw [he]
  nlinarith
end
end FractionalDimension.GKDistance
