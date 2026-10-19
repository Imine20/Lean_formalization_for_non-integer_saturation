import FractionalDimension.GKDirectionsRowBudget
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The opposite cross active set is controlled by actual line occurrences. -/
theorem directions_cross_active00_le_norm (d : GlobalData G I J) :
    (Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card ≤ d.norm := by
  classical
  have he := global_active_le_line_sum (view00 d.cross) d.c00 d.r00
    (fun _ => rfl)
  exact he.trans (Nat.le_add_right _ _)

/-- Both original active parts are bounded using the exact norm round trip. -/
theorem directions_original_active_le_norm (a : I → G) (b : J → G)
    (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB) :
    (directionsActive10 a p (d.word a b p q)).card ≤ d.norm ∧
    (globalActive01 b q (d.word a b p q)).card ≤ d.norm := by
  classical
  obtain ⟨h10,h01⟩ := global_original_corners a b p q CA CB d hd
  have hA := global_active_le_line_sum (view10 a p (d.word a b p q))
    (view10 a p (flatten11 a b p q d.c11)) (view10 a p (flatten00 d.r00))
    (fun h => (h10 h).2.2)
  have hB := global_active_le_line_sum (view01 b q (d.word a b p q))
    (view01 b q (flatten00 d.c00)) (view01 b q (flatten11 a b p q d.r11))
    (fun h => (h01 h).2.2)
  rw [global_original_norm a b p q d]
  exact ⟨hA.trans (Nat.le_add_right _ _), hB.trans (Nat.le_add_left _ _)⟩

/-- Opposite cross density instantiated at the genuine four-array data. -/
theorem directions_cross_exceptional11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb : ℝ) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (d.c11 h + d.r11 h) (d.c11 h) (d.r11 h))
    (hsmall : (d.norm : ℝ) ≤ alpha * rho / 2 * Fintype.card G) :
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 *
      (Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card /
      (alpha * rho * (Delta : ℝ)^2)^2 := by
  classical
  have hn : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast directions_cross_active00_le_norm d
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply directions_exceptional_density11 a b p q hi hj CA CB rho Delta alpha la lb H.primal
    H.rho_pos (by exact_mod_cast H.degree_pos) halpha ha hb d.cross d.c11 d.r11
    (by simpa only [global_cross_view11 a b p q CA CB d hd] using hm)
  rw [H.cardA, H.cardB]
  apply (div_le_iff₀ hg).mpr
  have hh := mul_le_mul_of_nonneg_left (hn.trans hsmall) (sq_nonneg (Delta : ℝ))
  nlinarith

/-- The full target exceptional set suffices for the actual C0 incidence budget. -/
theorem directions_joint_column_budget
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := view10 a p (flatten11 a b p q d.c11)
    let r := view10 a p (flatten00 d.r00)
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (globalOrdinaryColumnTargets b q c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro c r E
  apply counting_column_budget a b p q c r rho Delta alpha hα E
  intro h hh
  have he : ¬ alpha * Delta ≤
      ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ) := by
    simpa [E] using hh
  have hc : view11 a b p q (global10 a p c) h = d.c11 h := by
    simp only [c, global10_of_view, view11_flatten11]
  rw [hc]
  have hn : (nonzeroCols (d.c11 h) : ℝ) ≤
      ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (nonzeroCols (d.c11 h)) (nonzeroRows (d.r11 h))
  exact hn.trans (lt_of_not_ge he).le

/-- The full target exceptional set also pays for actual R0 row occurrences. -/
theorem directions_joint_row_budget
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := view01 b q (flatten00 d.c00)
    let r := view01 b q (flatten11 a b p q d.r11)
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsOrdinaryRowTargets a p c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro c r E
  apply directions_row_budget a b p q c r rho Delta alpha hα E
  intro h hh
  have he : ¬ alpha * Delta ≤
      ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ) := by
    simpa [E] using hh
  have hc : view11 a b p q (global01 b q r) h = d.r11 h := by
    simp only [r, global01_of_view, view11_flatten11]
  rw [hc]
  have hn : (nonzeroRows (d.r11 h) : ℝ) ≤
      ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left (nonzeroRows (d.r11 h)) (nonzeroCols (d.c11 h))
  exact hn.trans (lt_of_not_ge he).le
end
end FractionalDimension.GKDistance
