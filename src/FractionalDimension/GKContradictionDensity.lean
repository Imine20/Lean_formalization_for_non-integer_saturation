import FractionalDimension.GKContradictionSets
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The actual 00 exceptional term is controlled by the correct diagonal active part. -/
theorem contradiction_exceptional00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view00 d.cross h) (d.c00 h) (d.r00 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G) :
    let E := Finset.univ.filter (fun h => alpha*Delta ≤
      ((nonzeroCols (d.c00 h) + nonzeroRows (d.r00 h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4*(la*lb)^2*
      (Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card / (alpha*rho*(Delta : ℝ)^2)^2 := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.2
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).1
  apply global_exceptional_density00 a b p q CA CB rho Delta alpha la lb H.primal H.rho_pos hD halpha
    C.spectralA C.spectralB d.cross (d.c00) (d.r00) hm
  simpa only [H.cardA, H.cardB, globalActive11] using hs

/-- The actual 11 exceptional term is controlled by the correct diagonal active part. -/
theorem contradiction_exceptional11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view11 a b p q d.cross h) (d.c11 h) (d.r11 h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G) :
    let E := Finset.univ.filter (fun h => alpha*Delta ≤
      ((nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4*(la*lb)^2*
      (Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card / (alpha*rho*(Delta : ℝ)^2)^2 := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).1
  apply directions_exceptional_density11 a b p q C.inverseA C.inverseB CA CB rho Delta alpha la lb H.primal H.rho_pos hD halpha
    C.spectralA C.spectralB d.cross (d.c11) (d.r11) hm
  simpa only [H.cardA, H.cardB] using hs

/-- The actual 10 exceptional term is controlled by the correct diagonal active part. -/
theorem contradiction_exceptional10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view10 a p (d.word a b p q) h) (directionsC10 a b p q d h) (directionsR10 a p d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G) :
    let E := Finset.univ.filter (fun h => alpha*Delta ≤
      ((nonzeroCols (directionsC10 a b p q d h) + nonzeroRows (directionsR10 a p d h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4*(la*lb)^2*
      (Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card / (alpha*rho*(Delta : ℝ)^2)^2 := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).1
  apply directions_exceptional_density10 a b p q C.inverseA CA CB rho Delta alpha la lb H.primal H.rho_pos hD halpha
    C.spectralA C.spectralB (d.word a b p q) (directionsC10 a b p q d) (directionsR10 a p d) hm
  simpa only [H.cardA, H.cardB] using hs

/-- The actual 01 exceptional term is controlled by the correct diagonal active part. -/
theorem contradiction_exceptional01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb S : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2)
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (view01 b q (d.word a b p q) h) (directionsC01 b q d h) (directionsR01 a b p q d h))
    (hsmall : (d.norm : ℝ) ≤ alpha*rho/2*Fintype.card G) :
    let E := Finset.univ.filter (fun h => alpha*Delta ≤
      ((nonzeroCols (directionsC01 b q d h) + nonzeroRows (directionsR01 a b p q d h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4*(la*lb)^2*
      (Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card / (alpha*rho*(Delta : ℝ)^2)^2 := by
  classical
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hA : ((Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card : ℝ) ≤ d.norm := by
    exact_mod_cast (contradiction_all_active_le_norm a b p q CA CB d hd).2.1
  have hs := (contradiction_small_sets _ _ rho Delta alpha _ hg H.rho_pos hD hα hA hsmall).1
  apply directions_exceptional_density01 a b p q C.inverseB CA CB rho Delta alpha la lb H.primal H.rho_pos hD halpha
    C.spectralA C.spectralB (d.word a b p q) (directionsC01 b q d) (directionsR01 a b p q d) hm
  simpa only [H.cardA, H.cardB] using hs
end
end FractionalDimension.GKDistance
