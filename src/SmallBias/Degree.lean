import SmallBias.Transport
open scoped BigOperators
namespace SmallBias
/-- A dyadic degree within a factor two of the sufficient size, including dimension zero. -/
theorem exists_degree (n : ℕ) (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ k : ℕ, ((2^k:ℕ):ℝ) ≤ 16*(n+1)/ε^2 ∧
      ∃ a : Fin (2^k) → Bits n, Certificate a ∧
        ∀ f : Bits n → ℝ, (∑ x, f x)=0 →
          ∑ x, (cayley a f x)^2 ≤ ε^2*∑ x, (f x)^2 := by
  have he : 0<ε^2 := sq_pos_of_pos hε
  have he1 : ε^2≤1 := by nlinarith
  have hR : 1 ≤ 8*(n+1)/ε^2 := by
    apply (le_div_iff₀ he).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ)<2)
  refine ⟨k+1, ?_, ?_⟩
  · push_cast
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right hlo (by norm_num : (0:ℝ)≤2)
    calc
      (2:ℝ)^k * 2 ≤ (8*(n+1)/ε^2)*2 := hm
      _ = 16*(n+1)/ε^2 := by ring
  · obtain ⟨a,ha,hs⟩ := exists_power_two_auxiliary n (k+1)
    refine ⟨a,ha,fun f hf => ?_⟩
    have hp : (0:ℝ)<((2^(k+1):ℕ):ℝ) := by positivity
    have hc : 8*(n+1)/((2^(k+1):ℕ):ℝ) ≤ ε^2 := by
      apply (div_le_iff₀ hp).mpr
      have hh := (div_lt_iff₀ he).mp hhi
      push_cast
      nlinarith
    exact (hs f hf).trans (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg (fun x _ => sq_nonneg (f x))))
end SmallBias
