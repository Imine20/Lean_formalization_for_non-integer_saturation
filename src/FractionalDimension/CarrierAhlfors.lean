import FractionalDimension.CarrierCutoffs

/-!
# All-center polynomial ball growth from the proved carrier geometry

The scale comparisons used here are algebraic finite-product estimates; the
balanced construction supplies them in BalancedSuffixPowers. No ball growth,
covering estimate, or separator theorem is assumed.
-/

namespace FractionalDimension.CarrierGeometry

 theorem carrierBall_mono {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) {r R : ℕ} (hr : r ≤ R) :
    carrierBall encode c r ⊆ carrierBall encode c R := by
  intro d hd
  exact (mem_carrierBall _ _ _ _).mpr (((mem_carrierBall _ _ _ _).mp hd).trans hr)

theorem carrierBall_card_pos {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) (R : ℕ) :
    1 ≤ (carrierBall encode c R).card := by
  classical
  apply Finset.one_le_card.mpr
  exact ⟨c, by simp [SimpleGraph.dist_self]⟩

theorem carrierBall_card_le_total {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) (R : ℕ) :
    (carrierBall encode c R).card ≤ b^js.length*js.prod^2 := by
  have hc := Finset.card_le_univ (carrierBall encode c R)
  rwa [cell_card, sheet_card_from_encoding js encode] at hc

/-- Actual all-radius upper growth. The only scale premise concerns the exact
finite digit count versus the exact suffix product, proved for balanced ratios. -/
theorem carrierBall_power_upper {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A : ℕ) (hb : 1 ≤ b) (hupper : ∀ j ∈ S.ratios, j ≤ A)
    (alpha U : ℝ) (ha : 0 ≤ alpha) (hU : 0 < U)
    (hscale : ∀ k, k ≤ S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha)
    (c : Cell H S.length) (R : ℕ) (hR : 1 ≤ R) :
    ((carrierBall encode c R).card:ℝ) ≤
      ((1+9*(b:ℝ)^(4*A+4))*U)*(R:ℝ)^(alpha+2) := by
  have hRpos : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hRone : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hRpow : (R:ℝ)^(alpha+2) = (R:ℝ)^alpha*(R:ℝ)^2 := by
    rw [Real.rpow_add hRpos]
    norm_num
  have hcoarse : 0 ≤ (b:ℝ)^(4*A+4) := by positivity
  have hC : U ≤ (1+9*(b:ℝ)^(4*A+4))*U := by nlinarith
  have hC' : 9*U*(b:ℝ)^(4*A+4) ≤ (1+9*(b:ℝ)^(4*A+4))*U := by nlinarith
  by_cases hlarge : S.length ≤ R
  · have htotal : ((carrierBall encode c R).card:ℝ) ≤ (b:ℝ)^S.ratios.length*(S.length:ℝ)^2 := by
      exact_mod_cast carrierBall_card_le_total encode c R
    have hs := hscale 0 (Nat.zero_le _)
    simp only [Nat.sub_zero, suffixScale, List.drop_zero] at hs
    have hside : (S.length:ℝ) ≤ R := by exact_mod_cast hlarge
    have hpow : (S.length:ℝ)^alpha ≤ (R:ℝ)^alpha :=
      Real.rpow_le_rpow (by positivity) hside ha
    have hsq : (S.length:ℝ)^2 ≤ (R:ℝ)^2 := by nlinarith [sq_nonneg ((R:ℝ)-S.length)]
    calc
      _ ≤ (b:ℝ)^S.ratios.length*(S.length:ℝ)^2 := htotal
      _ ≤ (U*(S.length:ℝ)^alpha)*(S.length:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ (U*(R:ℝ)^alpha)*(R:ℝ)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hU.le) hsq (by positivity) (by positivity)
      _ = U*(R:ℝ)^(alpha+2) := by rw [hRpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  · have hsmall : R < S.length := by omega
    obtain ⟨k,hkm,hqR,hRq⟩ := exists_upper_ball_cutoff S A R hupper hR hsmall
    have hgeo : ((carrierBall encode c R).card:ℝ) ≤
        (b:ℝ)^(S.ratios.length-k)*(b:ℝ)^(4*A+4)*(2*(R:ℝ)+1)^2 := by
      exact_mod_cast carrierBall_card_upper_cutoff S encode hb c R k A hRq
    have hq : (suffixScale S.ratios k:ℝ) ≤ R := by exact_mod_cast hqR
    have hpow : (suffixScale S.ratios k:ℝ)^alpha ≤ (R:ℝ)^alpha :=
      Real.rpow_le_rpow (by positivity) hq ha
    have hs : (b:ℝ)^(S.ratios.length-k) ≤ U*(R:ℝ)^alpha :=
      (hscale k hkm).trans (mul_le_mul_of_nonneg_left hpow hU.le)
    have hsq : (2*(R:ℝ)+1)^2 ≤ 9*(R:ℝ)^2 := by nlinarith
    calc
      _ ≤ (b:ℝ)^(S.ratios.length-k)*(b:ℝ)^(4*A+4)*(2*(R:ℝ)+1)^2 := hgeo
      _ ≤ (U*(R:ℝ)^alpha)*(b:ℝ)^(4*A+4)*(9*(R:ℝ)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity)) hsq (by positivity) (by positivity)
      _ = (9*U*(b:ℝ)^(4*A+4))*(R:ℝ)^(alpha+2) := by rw [hRpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity)

/-- Actual all-center lower growth through the side length, including tiny
radii and boundary centers. -/
theorem carrierBall_power_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A : ℕ) (hA : 1 ≤ A) (hupper : ∀ j ∈ S.ratios, j ≤ A)
    (alpha l : ℝ) (ha : 0 ≤ alpha) (hl : 0 < l)
    (hscale : ∀ k, k ≤ S.ratios.length →
      l*(suffixScale S.ratios k:ℝ)^alpha ≤ (b:ℝ)^(S.ratios.length-k))
    (c : Cell H S.length) (R : ℕ) (hR : 1 ≤ R) (hRL : R ≤ S.length) :
    (min (1/(6:ℝ)^(alpha+2)) (l/(16*(6*(A:ℝ))^alpha)))*(R:ℝ)^(alpha+2) ≤
      ((carrierBall encode c R).card:ℝ) := by
  have hRpos : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have hApos : (0:ℝ) < A := by exact_mod_cast (show 0<A by omega)
  have hden : 0 < 16*(6*(A:ℝ))^alpha := by positivity
  have hRpow : (R:ℝ)^(alpha+2) = (R:ℝ)^alpha*(R:ℝ)^2 := by
    rw [Real.rpow_add hRpos]
    norm_num
  by_cases hsmall : R < 6
  · have hR6 : (R:ℝ) ≤ 6 := by exact_mod_cast hsmall.le
    have hp : (R:ℝ)^(alpha+2) ≤ (6:ℝ)^(alpha+2) :=
      Real.rpow_le_rpow hRpos.le hR6 (by linarith)
    have h6 : 0 < (6:ℝ)^(alpha+2) := by positivity
    have hcard : (1:ℝ) ≤ ((carrierBall encode c R).card:ℝ) := by exact_mod_cast carrierBall_card_pos encode c R
    calc
      _ ≤ (1/(6:ℝ)^(alpha+2))*(R:ℝ)^(alpha+2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div]; exact (div_le_one h6).mpr hp
      _ ≤ _ := hcard
  · have hR6 : 6 ≤ R := by omega
    obtain ⟨k,hkm,hRq,hgeo⟩ := carrierBall_card_lower_actual_cutoff S encode A R hupper c hR6 hRL
    have hRqr : (R:ℝ) ≤ (6*(A:ℝ))*(suffixScale S.ratios k:ℝ) := by exact_mod_cast hRq
    have hpow : (R:ℝ)^alpha ≤ (6*(A:ℝ))^alpha*(suffixScale S.ratios k:ℝ)^alpha := by
      have hp := Real.rpow_le_rpow hRpos.le hRqr ha
      rwa [Real.mul_rpow (by positivity) (by positivity)] at hp
    have hcoord : (R:ℝ)^2 ≤ 16*((R/4+1:ℕ):ℝ)^2 := by
      have hb : R ≤ 4*(R/4+1) := by omega
      have hbr : (R:ℝ) ≤ 4*((R/4+1:ℕ):ℝ) := by exact_mod_cast hb
      nlinarith [sq_nonneg ((R:ℝ)-4*((R/4+1:ℕ):ℝ))]
    have hgeor : (b:ℝ)^(S.ratios.length-k)*((R/4+1:ℕ):ℝ)^2 ≤
        ((carrierBall encode c R).card:ℝ) := by exact_mod_cast hgeo
    have hproduct : l*(R:ℝ)^(alpha+2) ≤
        (16*(6*(A:ℝ))^alpha)*((carrierBall encode c R).card:ℝ) := by
      calc
        _ = (l*(R:ℝ)^alpha)*(R:ℝ)^2 := by rw [hRpow]; ring
        _ ≤ (l*((6*(A:ℝ))^alpha*(suffixScale S.ratios k:ℝ)^alpha))*
            (16*((R/4+1:ℕ):ℝ)^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hl.le) hcoord (by positivity) (by positivity)
        _ = (16*(6*(A:ℝ))^alpha)*
            ((l*(suffixScale S.ratios k:ℝ)^alpha)*((R/4+1:ℕ):ℝ)^2) := by ring
        _ ≤ (16*(6*(A:ℝ))^alpha)*
            ((b:ℝ)^(S.ratios.length-k)*((R/4+1:ℕ):ℝ)^2) := by
          gcongr
          exact hscale k hkm
        _ ≤ _ := mul_le_mul_of_nonneg_left hgeor hden.le
    have hdiv : (l/(16*(6*(A:ℝ))^alpha))*(R:ℝ)^(alpha+2) ≤
        ((carrierBall encode c R).card:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).mpr
      simpa only [mul_comm] using hproduct
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hdiv

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.carrierBall_mono
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_pos
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_le_total
#print axioms FractionalDimension.CarrierGeometry.carrierBall_power_upper
#print axioms FractionalDimension.CarrierGeometry.carrierBall_power_lower