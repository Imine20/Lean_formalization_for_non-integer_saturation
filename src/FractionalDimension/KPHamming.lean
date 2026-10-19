import FractionalDimension.KPSparse

namespace FractionalDimension.KPHamming
open GKDistance GKLocalExistence
open scoped BigOperators
variable {K : Type*} [Fintype K]

/-- Weighted binomial bound, proved for the exact binary Hamming ball. -/
theorem hammingBall_weighted_le (t a : ℕ) (ha : 1 ≤ a) (ht : t ≤ Fintype.card K) :
    (hammingBall (K := K) t).card * a^(Fintype.card K-t) ≤ (a+1)^(Fintype.card K) := by
  rw [hammingBall_card, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range (t+1), a^(Fintype.card K-i) * (Fintype.card K).choose i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ t := by have := Finset.mem_range.mp hi; omega
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ((Fintype.card K).choose i)
        (Nat.pow_le_pow_right ha (by omega : Fintype.card K-t ≤ Fintype.card K-i))
    _ ≤ ∑ i ∈ Finset.range (Fintype.card K+1), a^(Fintype.card K-i) * (Fintype.card K).choose i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = _ := by simpa [Nat.add_comm] using (add_pow (1 : ℕ) a (Fintype.card K)).symm

/-- A concrete positive relative sparsity, with an elementary exponential bound.
No entropy or asymptotic estimate is imported as a hypothesis. -/
theorem hammingBall_length_1024 (d : ℕ) :
    (hammingBall (K := Fin (1024*d)) d).card ≤ 2^(14*d) := by
  have hb : (1025 : ℕ)^256 ≤ 2*1024^256 := by norm_num
  have hu := Nat.pow_le_pow_left hb (4*d)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hu
  have he : 256*(4*d) = 1024*d := by omega
  rw [he] at hu
  have h := (hammingBall_weighted_le (K := Fin (1024*d)) d 1024 (by decide) (by simp; omega)).trans (by simpa using hu)
  have hp : (2 : ℕ)^(4*d)*1024^(1024*d) = 2^(14*d)*1024^(1024*d-d) := by
    have hn : 1024*d-d = 1023*d := by omega
    rw [hn, show (1024 : ℕ) = 2^10 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  simp only [Fintype.card_fin] at h
  rw [hp] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

end FractionalDimension.KPHamming
