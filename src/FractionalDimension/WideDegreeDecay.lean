import FractionalDimension.WidePrepoweredAmplification
namespace FractionalDimension.WideDegreeDecay
open Filter
open scoped Topology

/-- The fixed endpoint/loop/inverse prefactor is absorbed by growing the number
of whole blocks, provided the STRICT per-block degree exponent inequality holds. -/
theorem eventual_decay (A d B beta : ℝ) (hA : 0 < A) (hd : 1 < d)
    (hB : 0 ≤ B) (hstrict : B * d^beta < 1) :
    ∀ᶠ k : ℕ in atTop, B^k ≤ 2 * (A*d^k)^(-beta) := by
  have hd0 : 0 < d := lt_trans (by norm_num) hd
  have hpositive : 0 < 2 * A^(-beta) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hA _)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg hB (Real.rpow_nonneg hd0.le _)) hstrict
  filter_upwards [hlim.eventually_le_const hpositive] with k hk
  have hc : d^beta * d^(-beta) = 1 := by
    rw [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero]
  have he : (B*d^beta)^k * (d^(-beta))^k = B^k := by
    rw [← mul_pow]
    congr 1
    rw [mul_assoc, hc, mul_one]
  have hp : (A*d^k)^(-beta) = A^(-beta) * (d^(-beta))^k := by
    rw [Real.mul_rpow hA.le (pow_nonneg hd0.le _)]
    congr 1
    rw [← Real.rpow_natCast_mul hd0.le, mul_comm (k : ℝ), Real.rpow_mul hd0.le,
      Real.rpow_natCast]
  calc
    B^k = (B*d^beta)^k * (d^(-beta))^k := he.symm
    _ ≤ (2*A^(-beta)) * (d^(-beta))^k :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 2*(A*d^k)^(-beta) := by rw [hp]; ring

/-- All sufficiently large block counts simultaneously meet the bound and any
requested degree threshold; no intersection of arbitrary available-degree sets. -/
theorem exists_large_degree (A d B beta L : ℝ) (hA : 0 < A) (hd : 1 < d)
    (hB : 0 ≤ B) (hstrict : B*d^beta < 1) :
    ∃ k : ℕ, L ≤ A*d^k ∧ B^k ≤ 2*(A*d^k)^(-beta) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt hd
  have hlarge : ∀ᶠ k : ℕ in atTop, L/A ≤ d^k := ht.eventually_ge_atTop (L/A)
  obtain ⟨k,hk,hdec⟩ := (hlarge.and (eventual_decay A d B beta hA hd hB hstrict)).exists
  refine ⟨k, ?_, hdec⟩
  exact (div_le_iff₀ hA).mp hk |>.trans_eq (mul_comm _ _)
end FractionalDimension.WideDegreeDecay
