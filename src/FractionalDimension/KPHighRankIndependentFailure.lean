import FractionalDimension.KPHighRankIndependentHamming

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension

/-- The actual primal low-weight high-rank failure occupies at most one eighth
of the exact independent fixed-dimensional pair ensemble. -/
theorem primal_failure_scaled (d : ℕ) (hd : 1 ≤ d) :
    8 * (highRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card ≤
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card := by
  have h := highRankBad_scaled_le (1024*d) (256*d) (768*d) (256*d) (d^2/4)
    (32768*d^2) 2 (fixed_matrix_quarter_scaled d hd)
  have hb := lowMatrices_length_1024 d
  have he : 14336*d^2+4 ≤ 32768*d^2 := by nlinarith [Nat.one_le_pow 2 d hd]
  have hp : 8*2*2^(14336*d^2) ≤ (2:ℕ)^(32768*d^2) := by
    calc
      _ = 2^(14336*d^2+4) := by rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have hh := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hb))
  have hpp := Nat.mul_le_mul_right
    ((pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card) hp
  apply Nat.le_of_mul_le_mul_right (c := 2^(32768*d^2)) _ (by positivity)
  nlinarith [Nat.mul_le_mul_left 8 hh]

/-- Rational probability in the actual nonempty independent ensemble. -/
theorem primal_failure_fraction (d : ℕ) (hd : 1 ≤ d) :
    ((highRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card : ℚ) /
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card ≤ 1/8 := by
  have ha := ensemble_card_pos (K := Fin (1024*d)) (256*d) (by simp; omega)
  have hb := ensemble_card_pos (K := Fin (1024*d)) (768*d) (by simp; omega)
  have hp : (0:ℚ) < (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card := by
    simp only [pairEnsemble, product_card]
    exact_mod_cast Nat.mul_pos ha hb
  apply (div_le_iff₀ hp).mpr
  have hh : (8:ℚ) * (highRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card ≤
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card := by
    exact_mod_cast primal_failure_scaled d hd
  linarith

end FractionalDimension.KPHighRankIndependent
