import FractionalDimension.GKSlackCoefficients
import FractionalDimension.GKContradictionDensity
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Controlled actual 00 column mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_column_mass00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view01 b q (d.word a b p q) h) (directionsC01 b q d h) (directionsR01 a b p q d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroRows ((d.r00) g) : ℝ) ≤ rho*Delta/2
      then nonzeroCols ((d.c00) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.2
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_column_clustering00_01 a b p q C.inverseA C.inverseB CA CB
    rho Delta la H.primal H.rho_pos hD C.spectralA d.cross
    (d.c00) (d.r00) (fun h => (hd.1 h).1) (fun _ => rfl)
    (by simpa only [H.cardA] using hs)
  have he := contradiction_exceptional01 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_column_budget00_01 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardB] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha la la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hla hla hlb halphaSmall hdegree)

/-- Controlled actual 01 column mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_column_mass01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view00 d.cross h) (d.c00 h) (d.r00 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroRows ((directionsR01 a b p q d) g) : ℝ) ≤ rho*Delta/2
      then nonzeroCols ((directionsC01 b q d) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_column_clustering01_00 a b p q C.inverseA C.inverseB CA CB
    rho Delta la H.primal H.rho_pos hD C.spectralA (d.word a b p q)
    (directionsC01 b q d) (directionsR01 a b p q d) (fun h => (horig.2 h).1) (fun h => (horig.2 h).2.2)
    (by simpa only [H.cardA] using hs)
  have he := contradiction_exceptional00 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_column_budget01_00 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardB] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha la la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hla hla hlb halphaSmall hdegree)

/-- Controlled actual 10 column mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_column_mass10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view11 a b p q d.cross h) (d.c11 h) (d.r11 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroRows ((directionsR10 a p d) g) : ℝ) ≤ rho*Delta/2
      then nonzeroCols ((directionsC10 a b p q d) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_column_clustering10_11 a b p q C.inverseA C.inverseB CA CB
    rho Delta la H.primal H.rho_pos hD C.spectralA (d.word a b p q)
    (directionsC10 a b p q d) (directionsR10 a p d) (fun h => (horig.1 h).1) (fun h => (horig.1 h).2.2)
    (by simpa only [H.cardA] using hs)
  have he := contradiction_exceptional11 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_column_budget10_11 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardB] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha la la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hla hla hlb halphaSmall hdegree)

/-- Controlled actual 11 column mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_column_mass11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view10 a p (d.word a b p q) h) (directionsC10 a b p q d h) (directionsR10 a p d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroRows ((d.r11) g) : ℝ) ≤ rho*Delta/2
      then nonzeroCols ((d.c11) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_column_clustering11_10 a b p q C.inverseA C.inverseB CA CB
    rho Delta la H.primal H.rho_pos hD C.spectralA d.cross
    (d.c11) (d.r11) (fun h => (hd.1 h).2.2.1) (global_cross_view11 a b p q CA CB d hd)
    (by simpa only [H.cardA] using hs)
  have he := contradiction_exceptional10 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_column_budget11_10 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardB] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha la la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hla hla hlb halphaSmall hdegree)

/-- Controlled actual 00 row mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_row_mass00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view10 a p (d.word a b p q) h) (directionsC10 a b p q d h) (directionsR10 a p d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroCols ((d.c00) g) : ℝ) ≤ rho*Delta/2
      then nonzeroRows ((d.r00) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.2
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_row_clustering00_10 a b p q C.inverseA C.inverseB CA CB
    rho Delta lb H.primal H.rho_pos hD C.spectralB d.cross
    (d.c00) (d.r00) (fun h => (hd.1 h).2.1) (fun _ => rfl)
    (by simpa only [H.cardB] using hs)
  have he := contradiction_exceptional10 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_row_budget00_10 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardA] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha lb la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hlb hla hlb halphaSmall hdegree)

/-- Controlled actual 10 row mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_row_mass10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view00 d.cross h) (d.c00 h) (d.r00 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroCols ((directionsC10 a b p q d) g) : ℝ) ≤ rho*Delta/2
      then nonzeroRows ((directionsR10 a p d) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_row_clustering10_00 a b p q C.inverseA C.inverseB CA CB
    rho Delta lb H.primal H.rho_pos hD C.spectralB (d.word a b p q)
    (directionsC10 a b p q d) (directionsR10 a p d) (fun h => (horig.1 h).2.1) (fun h => (horig.1 h).2.2)
    (by simpa only [H.cardB] using hs)
  have he := contradiction_exceptional00 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_row_budget10_00 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardA] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha lb la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hlb hla hlb halphaSmall hdegree)

/-- Controlled actual 01 row mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_row_mass01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view11 a b p q d.cross h) (d.c11 h) (d.r11 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroCols ((directionsC01 b q d) g) : ℝ) ≤ rho*Delta/2
      then nonzeroRows ((directionsR01 a b p q d) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_row_clustering01_11 a b p q C.inverseA C.inverseB CA CB
    rho Delta lb H.primal H.rho_pos hD C.spectralB (d.word a b p q)
    (directionsC01 b q d) (directionsR01 a b p q d) (fun h => (horig.2 h).2.1) (fun h => (horig.2 h).2.2)
    (by simpa only [H.cardB] using hs)
  have he := contradiction_exceptional11 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_row_budget01_11 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardA] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha lb la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hlb hla hlb halphaSmall hdegree)

/-- Controlled actual 11 row mass; the target exception uses its diagonal opposite. -/
theorem slack_contradiction_row_mass11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view01 b q (d.word a b p q) h) (directionsC01 b q d h) (directionsR01 a b p q d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G)
    (hAc : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ S)
    (hAd : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ S) :
    ((∑ g, if (nonzeroCols ((d.c11) g) : ℝ) ≤ rho*Delta/2
      then nonzeroRows ((d.r11) g) else 0 : ℕ) : ℝ) ≤ 5/64*S := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).2
  have horig := global_original_corners a b p q CA CB d hd
  have ht := directions_row_clustering11_01 a b p q C.inverseA C.inverseB CA CB
    rho Delta lb H.primal H.rho_pos hD C.spectralB d.cross
    (d.c11) (d.r11) (fun h => (hd.1 h).2.2.2) (global_cross_view11 a b p q CA CB d hd)
    (by simpa only [H.cardB] using hs)
  have he := contradiction_exceptional01 a b p q CA CB rho Delta H alpha la lb S C
    halpha hα d hd hm hsmall
  have hb := directions_row_budget11_01 a b p q d rho Delta alpha
    (mul_nonneg halpha.le hD.le)
  dsimp only at hb he
  rw [H.cardA] at hb
  have hcost := add_le_add
    (mul_le_mul_of_nonneg_left ht (mul_nonneg halpha.le hD.le))
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Delta))
  exact (hb.trans hcost).trans (slack_budget_coefficient rho Delta K alpha lb la lb _ _ S
    hK H.rho_pos hD halpha (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAc hAd
    hlb hla hlb halphaSmall hdegree)
end
end FractionalDimension.GKDistance
