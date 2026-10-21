import FractionalDimension.GKDistance
namespace FractionalDimension.GKDistance
open scoped BigOperators

section Indicators
variable {K : Type*} [Fintype K] [DecidableEq K]

def indicator (s : Finset K) (k : K) : ℝ := if k ∈ s then 1 else 0

@[simp] theorem indicator_sum (s : Finset K) : (∑ k, indicator s k) = s.card := by
  simp [indicator]

@[simp] theorem indicator_sq (s : Finset K) (k : K) : (indicator s k)^2 = indicator s k := by
  simp [indicator]

noncomputable def centered (s : Finset K) (k : K) : ℝ :=
  indicator s k - (s.card : ℝ) / Fintype.card K

theorem centered_sum [Nonempty K] (s : Finset K) : (∑ k, centered s k) = 0 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, Finset.sum_sub_distrib, indicator_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem centered_energy [Nonempty K] (s : Finset K) :
    (∑ k, (centered s k)^2) = s.card - (s.card : ℝ)^2 / Fintype.card K := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (k : K) : (centered s k)^2 = indicator s k -
      2 * ((s.card : ℝ) / Fintype.card K) * indicator s k +
      ((s.card : ℝ) / Fintype.card K)^2 := by
    unfold centered
    nlinarith [indicator_sq s k]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [indicator_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem centered_energy_le [Nonempty K] (s : Finset K) :
    (∑ k, (centered s k)^2) ≤ s.card := by
  rw [centered_energy]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
end Indicators

section CayleyMixing
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Real edge count of the actual diagonal multigraph, counting occurrences. -/
def diagonalEdges (a : I → G) (b : J → G) (s t : Finset G) : ℝ :=
  ∑ g, indicator s g * leftAdj a (rightAdj b (indicator t)) g

theorem diagonal_centered (a : I → G) (b : J → G) (t : Finset G) (g : G) :
    leftAdj a (rightAdj b (centered t)) g =
      leftAdj a (rightAdj b (indicator t)) g -
        (Fintype.card I : ℝ) * Fintype.card J * ((t.card : ℝ) / Fintype.card G) := by
  simp only [leftAdj, rightAdj, centered, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Unnormalized expander mixing for the diagonal multigraph. -/
theorem diagonal_set_mixing_sq (a : I → G) (b : J → G) (la lb : ℝ)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (s t : Finset G) :
    (diagonalEdges a b s t -
      (Fintype.card I : ℝ) * Fintype.card J * s.card * t.card / Fintype.card G)^2 ≤
      (la * lb)^2 * s.card * t.card := by
  have hm := diagonal_mixing_sq a b la lb ha hb (indicator s) (centered t) (centered_sum t)
  have he : (∑ g, indicator s g * leftAdj a (rightAdj b (centered t)) g) =
      diagonalEdges a b s t -
      (Fintype.card I : ℝ) * Fintype.card J * s.card * t.card / Fintype.card G := by
    simp_rw [diagonal_centered, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, indicator_sum]
    unfold diagonalEdges
    ring
  rw [he] at hm
  have hs : energy (indicator s) = s.card := by simp [energy]
  rw [hs] at hm
  have ht : energy (centered t) ≤ t.card := centered_energy_le t
  calc
    _ ≤ (s.card : ℝ) * ((la * lb)^2 * energy (centered t)) := hm
    _ ≤ (s.card : ℝ) * ((la * lb)^2 * t.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Quantitative exceptional-vertex bound used in the LZ counting argument.
The premises here are edge density and set size, not code distance. -/
theorem high_degree_set_bound (a : I → G) (b : J → G) (la lb d : ℝ)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (s t : Finset G) (hd : 0 < d)
    (hdeg : d * s.card ≤ diagonalEdges a b s t)
    (hsmall : (Fintype.card I : ℝ) * Fintype.card J * t.card / Fintype.card G ≤ d / 2) :
    (s.card : ℝ) ≤ 4 * (la * lb)^2 * t.card / d^2 := by
  have hm := diagonal_set_mixing_sq a b la lb ha hb s t
  have hs : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have he : d / 2 * s.card ≤ diagonalEdges a b s t -
      (Fintype.card I : ℝ) * Fintype.card J * s.card * t.card / Fintype.card G := by
    have hmul := mul_le_mul_of_nonneg_right hsmall hs
    have hid : (Fintype.card I : ℝ) * Fintype.card J * t.card / Fintype.card G * s.card =
        (Fintype.card I : ℝ) * Fintype.card J * s.card * t.card / Fintype.card G := by ring
    rw [hid] at hmul
    linarith
  have hepos : (0 : ℝ) ≤ d / 2 * s.card := mul_nonneg (by linarith) hs
  have hsq := sq_le_sq₀ hepos (hepos.trans he)
  have hsq' := hsq.mpr he
  have hd2 : 0 < d^2 := sq_pos_of_pos hd
  apply (le_div_iff₀ hd2).mpr
  by_cases hz : (s.card : ℝ) = 0
  · rw [hz, zero_mul]
    positivity
  · have hspos : (0 : ℝ) < s.card := lt_of_le_of_ne hs (Ne.symm hz)
    have hc : (d^2 * s.card - 4 * (la * lb)^2 * t.card) * s.card ≤ 0 := by
      nlinarith [hsq']
    have : d^2 * s.card - 4 * (la * lb)^2 * t.card ≤ 0 :=
      by
        by_contra hpos
        have hp := mul_pos (lt_of_not_ge hpos) hspos
        linarith
    nlinarith
end CayleyMixing
end FractionalDimension.GKDistance
