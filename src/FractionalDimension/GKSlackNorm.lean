import FractionalDimension.GKSlackMasses
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- LZ8 for the actual four arrays: a nonzero word with all four local minima
cannot have small joint norm. All eight occurrence budgets are proved above. -/
theorem slack_contradiction_joint_norm_lower
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2) (hcancel : alpha ≤ rho/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm00 : ∀ h, MinimalDecomposition CA CB (view00 d.cross h) (d.c00 h) (d.r00 h))
    (hm11 : ∀ h, MinimalDecomposition CA CB (view11 a b p q d.cross h) (d.c11 h) (d.r11 h))
    (hm10 : ∀ h, MinimalDecomposition CA CB (view10 a p (d.word a b p q) h)
      (directionsC10 a b p q d h) (directionsR10 a p d h))
    (hm01 : ∀ h, MinimalDecomposition CA CB (view01 b q (d.word a b p q) h)
      (directionsC01 b q d h) (directionsR01 a b p q d h))
    (hne : d.word a b p q ≠ 0) :
    alpha*rho/2*Fintype.card G < (d.norm : ℝ) := by
  classical
  by_contra hn
  have hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G := le_of_not_gt hn
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hD1 : (1 : ℝ) ≤ Delta := by
    have hh : 1 ≤ Delta := H.degree_pos
    exact_mod_cast hh
  let A00 := (Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card
  let A10 := (Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card
  let A01 := (Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card
  let A11 := (Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card
  let S : ℝ := A00 + A10 + A01 + A11
  have hS00 : (A00 : ℝ) ≤ S := by
    dsimp only [S]
    linarith [(show (0 : ℝ) ≤ A00 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A10 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A01 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A11 from Nat.cast_nonneg _)]
  have hS10 : (A10 : ℝ) ≤ S := by
    dsimp only [S]
    linarith [(show (0 : ℝ) ≤ A00 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A10 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A01 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A11 from Nat.cast_nonneg _)]
  have hS01 : (A01 : ℝ) ≤ S := by
    dsimp only [S]
    linarith [(show (0 : ℝ) ≤ A00 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A10 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A01 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A11 from Nat.cast_nonneg _)]
  have hS11 : (A11 : ℝ) ≤ S := by
    dsimp only [S]
    linarith [(show (0 : ℝ) ≤ A00 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A10 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A01 from Nat.cast_nonneg _), (show (0 : ℝ) ≤ A11 from Nat.cast_nonneg _)]
  have hcolumn00 := slack_contradiction_column_mass00 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm01 hsmall hS11 hS10
  have hcolumn01 := slack_contradiction_column_mass01 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm00 hsmall hS10 hS11
  have hcolumn10 := slack_contradiction_column_mass10 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm11 hsmall hS01 hS00
  have hcolumn11 := slack_contradiction_column_mass11 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm10 hsmall hS00 hS01
  have hrow00 := slack_contradiction_row_mass00 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm10 hsmall hS11 hS01
  have hrow10 := slack_contradiction_row_mass10 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm00 hsmall hS01 hS11
  have hrow01 := slack_contradiction_row_mass01 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm11 hsmall hS10 hS00
  have hrow11 := slack_contradiction_row_mass11 a b p q CA CB rho Delta H
    K alpha la lb S C hK halpha hα hla hlb halphaSmall hdegree d hd hm01 hsmall hS00 hS10
  have he00 := contradiction_exceptional00 a b p q CA CB rho Delta H
    alpha la lb S C halpha hα d hd hm00 hsmall
  have he00' := he00.trans (slack_exception_coefficient rho Delta K alpha la lb _ S
    hK H.rho_pos hD1 halpha (Nat.cast_nonneg _) hS11 hla hlb hdegree)
  have he10 := contradiction_exceptional10 a b p q CA CB rho Delta H
    alpha la lb S C halpha hα d hd hm10 hsmall
  have he10' := he10.trans (slack_exception_coefficient rho Delta K alpha la lb _ S
    hK H.rho_pos hD1 halpha (Nat.cast_nonneg _) hS01 hla hlb hdegree)
  have he01 := contradiction_exceptional01 a b p q CA CB rho Delta H
    alpha la lb S C halpha hα d hd hm01 hsmall
  have he01' := he01.trans (slack_exception_coefficient rho Delta K alpha la lb _ S
    hK H.rho_pos hD1 halpha (Nat.cast_nonneg _) hS10 hla hlb hdegree)
  have he11 := contradiction_exceptional11 a b p q CA CB rho Delta H
    alpha la lb S C halpha hα d hd hm11 hsmall
  have he11' := he11.trans (slack_exception_coefficient rho Delta K alpha la lb _ S
    hK H.rho_pos hD1 halpha (Nat.cast_nonneg _) hS00 hla hlb hdegree)
  have horig := global_original_corners a b p q CA CB d hd
  have hactive00 : (A00 : ℝ) ≤ 11/64*S :=
    contradiction_active_budget (view00 d.cross) (d.c00) (d.r00) (fun _ => rfl)
      rho Delta alpha S hD.le hcancel hcolumn00 hrow00 he00'
  have hactive10 : (A10 : ℝ) ≤ 11/64*S :=
    contradiction_active_budget (view10 a p (d.word a b p q)) (directionsC10 a b p q d) (directionsR10 a p d) (fun h => (horig.1 h).2.2)
      rho Delta alpha S hD.le hcancel hcolumn10 hrow10 he10'
  have hactive01 : (A01 : ℝ) ≤ 11/64*S :=
    contradiction_active_budget (view01 b q (d.word a b p q)) (directionsC01 b q d) (directionsR01 a b p q d) (fun h => (horig.2 h).2.2)
      rho Delta alpha S hD.le hcancel hcolumn01 hrow01 he01'
  have hactive11 : (A11 : ℝ) ≤ 11/64*S :=
    contradiction_active_budget (view11 a b p q d.cross) (d.c11) (d.r11) (global_cross_view11 a b p q CA CB d hd)
      rho Delta alpha S hD.le hcancel hcolumn11 hrow11 he11'
  have hSzero : S = 0 := by
    have hsum : (A00 : ℝ) + A10 + A01 + A11 = S := rfl
    have hSpos : 0 ≤ S := ((show (0 : ℝ) ≤ A00 from Nat.cast_nonneg _)).trans hS00
    linarith
  have hA10zero : A10 = 0 := by
    have hh : (A10 : ℝ) = 0 := by linarith [(show (0 : ℝ) ≤ A10 from Nat.cast_nonneg _)]
    exact_mod_cast hh
  have hw0 : view10 a p (d.word a b p q) = 0 := by
    funext h
    by_contra hz
    have hm : h ∈ Finset.univ.filter (fun g => view10 a p (d.word a b p q) g ≠ 0) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply] using hz
    have hp := Finset.card_pos.mpr ⟨h, hm⟩
    change 0 < A10 at hp
    omega
  apply hne
  funext f
  have hh := congrFun (congrFun (congrFun hw0 (a f.2.1 * f.1)) (p f.2.1)) f.2.2
  simpa [view10, mul_assoc] using hh
end
end FractionalDimension.GKDistance
