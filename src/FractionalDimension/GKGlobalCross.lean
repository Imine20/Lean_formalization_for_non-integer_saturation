import FractionalDimension.GKGlobalCancellation
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The physical cross-sum x0 on the actual face set. -/
def GlobalData.cross (d : GlobalData G I J) : Face G I J → F2 :=
  flatten00 d.c00 + flatten00 d.r00

/-- Conservation identifies the two physical descriptions of x0. -/
theorem global_cross_conservation (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB) :
    d.cross = flatten11 a b invI invJ d.c11 + flatten11 a b invI invJ d.r11 := by
  ext f
  have hh := congrFun hd.2 f
  change flatten11 a b invI invJ d.c11 f + flatten00 d.r00 f =
    flatten00 d.c00 f + flatten11 a b invI invJ d.r11 f at hh
  change flatten00 d.c00 f + flatten00 d.r00 f =
    flatten11 a b invI invJ d.c11 f + flatten11 a b invI invJ d.r11 f
  linear_combination (norm := ring_nf) -hh
  rw [show (2 : F2) = 0 by decide]
  simp

@[simp] theorem global_cross_view00 (d : GlobalData G I J) (h : G) :
    view00 d.cross h = d.c00 h + d.r00 h := rfl

theorem global_cross_view11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB) (h : G) :
    view11 a b invI invJ d.cross h = d.c11 h + d.r11 h := by
  rw [global_cross_conservation a b invI invJ CA CB d hd]
  have he : flatten11 a b invI invJ d.c11 + flatten11 a b invI invJ d.r11 =
      flatten11 a b invI invJ (d.c11 + d.r11) := rfl
  rw [he, view11_flatten11]
  rfl

/-- The active-set size bound is a direct count of local nonzero lines. -/
theorem global_active_le_line_sum (z c r : G → I → J → F2)
    (he : ∀ h, z h = c h + r h) :
    (Finset.univ.filter (fun h => z h ≠ 0)).card ≤
      ∑ h, (nonzeroCols (c h) + nonzeroRows (r h)) := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro h _
  split_ifs with hz
  · exact active_pos hz (he h)
  · exact Nat.zero_le _

theorem global_cross_active11_le_norm (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB) :
    (globalActive11 a b invI invJ d.cross).card ≤ d.norm := by
  classical
  have he := global_active_le_line_sum (view11 a b invI invJ d.cross) d.c11 d.r11
    (global_cross_view11 a b invI invJ CA CB d hd)
  exact he.trans (Nat.le_add_left _ _)

/-- The actual cross-sum exceptional density follows from joint minimality
and a small total norm, with explicit degree/spectral parameters. -/
theorem global_cross_exceptional_density
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb : ℝ) (halpha : 0 < alpha)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB)
    (hm : ∀ h, MinimalDecomposition CA CB (d.c00 h + d.r00 h) (d.c00 h) (d.r00 h))
    (hsmall : (d.norm : ℝ) ≤ alpha * rho / 2 * Fintype.card G) :
    let E : Finset G := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (d.c00 h) + nonzeroRows (d.r00 h) : ℕ) : ℝ))
    (E.card : ℝ) ≤ 4 * (la * lb)^2 * d.norm / (alpha * rho * (Delta : ℝ)^2)^2 := by
  classical
  intro E
  have hnR : ((globalActive11 a b invI invJ d.cross).card : ℝ) ≤ (d.norm : ℝ) := by
    exact_mod_cast global_cross_active11_le_norm a b invI invJ CA CB d hd
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsmall' : (Fintype.card I : ℝ) * Fintype.card J *
      (globalActive11 a b invI invJ d.cross).card / Fintype.card G ≤
        alpha * rho * (Delta : ℝ)^2 / 2 := by
    rw [H.cardA,H.cardB]
    apply (div_le_iff₀ hcard).mpr
    have hh := mul_le_mul_of_nonneg_left (hnR.trans hsmall) (sq_nonneg (Delta : ℝ))
    nlinarith
  have he := global_exceptional_density00 a b invI invJ CA CB rho Delta alpha la lb H.primal
    H.rho_pos (by exact_mod_cast H.degree_pos) halpha ha hb d.cross d.c00 d.r00
    (by simpa only [global_cross_view00] using hm) hsmall'
  have hcoef : 0 ≤ 4 * (la * lb)^2 := by positivity
  exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnR hcoef) (sq_nonneg _))
end
end FractionalDimension.GKDistance
