import FractionalDimension.KPHighRankIndependentCounting

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection

/-- Fixed actual matrix in the exact independent quarter/three-quarter ensemble.
This statement makes no Hamming-weight assumption and is uniform over matrices. -/
theorem fixed_matrix_quarter_scaled (d : ℕ) (hd : 1 ≤ d)
    (M : Fin (1024*d) → Fin (1024*d) → F2) (hr : 256*d < Matrix.rank M) :
    (matrixPairs (256*d) (768*d) M).card * 2^(32768*d^2) ≤
      2 * (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card := by
  let r := Matrix.rank M
  have hlarge : 256*d < r := hr
  have hsmall : r ≤ 1024*d := Matrix.rank_le_width M
  have hk : 128*d ≤ r := by omega
  have hex : r - (r-128*d+1)+1 = 128*d := by omega
  apply matrixPairs_scaled_le (256*d) (768*d) (r-128*d+1) (128*d) (32768*d^2) M
  · simp; omega
  · simp; omega
  · change r-128*d+1 ≤ r
    omega
  · change r-128*d+1+128*d ≤ r+1
    omega
  · simp only [Fintype.card_fin]
    change 32768*d^2 + (r-(r-128*d+1)+1)*(r-128*d+1) ≤
      (r-128*d+1)*(1024*d-256*d)
    rw [hex]
    have he : 1024*d-256*d = 768*d := by omega
    rw [he]
    have hk' : 128*d ≤ r-128*d+1 := by omega
    nlinarith [Nat.mul_le_mul_right (640*d) hk']
  · simp only [Fintype.card_fin]
    have he : 1024*d-768*d = 256*d := by omega
    rw [he]
    nlinarith

/-- Probability is an actual fraction of the finite independent ensemble. -/
theorem fixed_matrix_quarter_fraction (d : ℕ) (hd : 1 ≤ d)
    (M : Fin (1024*d) → Fin (1024*d) → F2) (hr : 256*d < Matrix.rank M) :
    ((matrixPairs (256*d) (768*d) M).card : ℚ) /
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card ≤
      2 / (2 : ℚ)^(32768*d^2) := by
  have hp : (0 : ℚ) <
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card := by
    have ha := ensemble_card_pos (K := Fin (1024*d)) (256*d) (by simp; omega)
    have hb := ensemble_card_pos (K := Fin (1024*d)) (768*d) (by simp; omega)
    simp only [pairEnsemble, product_card]
    exact_mod_cast Nat.mul_pos ha hb
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  exact_mod_cast fixed_matrix_quarter_scaled d hd M hr

end FractionalDimension.KPHighRankIndependent
