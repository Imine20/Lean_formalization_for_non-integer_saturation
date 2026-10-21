import InitialGap.MatrixCount
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 1000000
open scoped BigOperators
namespace InitialGap.AnalyticDensity20261016
noncomputable section

lemma linear_le_geometric (q : ℝ) (hq : 1 < q) (v : ℕ) :
    (v : ℝ) + 1 ≤ (1 + (q-1)⁻¹) * q^v := by
  have hb := one_add_mul_sub_le_pow (by linarith : (-1:ℝ) ≤ q) v
  have hp : 0 < q-1 := by linarith
  have hi : 0 < (q-1)⁻¹ := inv_pos.mpr hp
  have h := mul_le_mul_of_nonneg_left hb hi.le
  have he : (q-1)⁻¹ * (1 + (v:ℝ)*(q-1)) = (q-1)⁻¹ + v := by
    field_simp
  rw [he] at h
  have hpow : 1 ≤ q^v := one_le_pow₀ hq.le
  nlinarith

lemma exponent_add_one_le_two_pow (v : ℕ) : (v : ℝ)+1 ≤ (2:ℝ)^v := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [pow_succ]
    push_cast
    have : 1 ≤ (2:ℝ)^v := one_le_pow₀ (by norm_num)
    linarith

 theorem divisor_power_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m:ℝ)^η := by
  have hq : 1 < (2:ℝ)^η := Real.one_lt_rpow (by norm_num) hη
  let C₀ : ℝ := 1 + ((2:ℝ)^η-1)⁻¹
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 < ((2:ℝ)^η-1) := by linarith
    linarith [inv_pos.mpr this]
  obtain ⟨P, hP⟩ := exists_nat_gt ((2:ℝ)^(1/η))
  have hlarge (p : ℕ) (hp : P ≤ p) : 2 ≤ (p:ℝ)^η := by
    have hpp : (2:ℝ)^(1/η) ≤ p := hP.le.trans (by exact_mod_cast hp)
    have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^(1/η)) hpp hη.le
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
    simpa [ne_of_gt hη] using hh
  refine ⟨C₀^P, by positivity, ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by omega
  let s := m.primeFactors
  let c : ℕ → ℝ := fun p => if p < P then C₀ else 1
  have hc (p : ℕ) : 1 ≤ c p := by dsimp [c]; split_ifs <;> simpa using hC₀
  have hlocal (p : ℕ) (hp : p ∈ s) :
      (m.factorization p : ℝ)+1 ≤ c p * ((p:ℝ)^η)^(m.factorization p) := by
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hmono : (2:ℝ)^η ≤ (p:ℝ)^η :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hη.le
    dsimp [c]
    split_ifs with hsmall
    · exact (linear_le_geometric _ hq _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmono _) (by positivity))
    · simpa using (exponent_add_one_le_two_pow (m.factorization p)).trans
        (pow_le_pow_left₀ (by norm_num) (hlarge p (by omega)) _)
  have hconst : ∏ p ∈ s, c p ≤ C₀^P := by
    calc
      _ = ∏ p ∈ s.filter (· < P), C₀ := by
        simp [c, Finset.prod_ite, Finset.filter_not]
      _ = C₀ ^ (s.filter (· < P)).card := by simp
      _ ≤ C₀^P := by
        apply pow_le_pow_right₀ hC₀
        exact (Finset.card_le_card (show s.filter (· < P) ⊆ Finset.range P from
          fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans (by simp)
  have hprod : (∏ p ∈ s, ((p:ℝ)^η)^(m.factorization p)) = (m:ℝ)^η := by
    have he (p v : ℕ) : ((p:ℝ)^η)^v = ((p:ℝ)^v)^η := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm]
    simp_rw [he]
    rw [Real.finset_prod_rpow]
    · have hn : ∏ p ∈ s, p^(m.factorization p) = m := (Nat.prod_primeFactors_pow_factorization (n := m) hm0).symm
      norm_cast
      rw [hn]
    · intro p hp; positivity
  rw [Nat.card_divisors hm0, Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ s, c p * ((p:ℝ)^η)^(m.factorization p) :=
      Finset.prod_le_prod₀ (fun p hp => by positivity) hlocal
    _ = (∏ p ∈ s, c p) * (m:ℝ)^η := by rw [Finset.prod_mul_distrib, hprod]
    _ ≤ C₀^P * (m:ℝ)^η := mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Zero is handled by the actual empty divisor set, not a positive power estimate. -/
theorem divisorEnvelope_power_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℤ, 0 ≤ R →
      (Density20261016.divisorEnvelope R : ℝ) ≤ C * ((3*R^2+1 : ℤ):ℝ)^η := by
  obtain ⟨C, hC, hb⟩ := divisor_power_bound η hη
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hB : (0:ℤ) ≤ 3*R^2+1 := by positivity
  have hBn : (0:ℝ) ≤ ((3*R^2+1 : ℤ):ℝ) := by exact_mod_cast hB
  have hall (m : ℕ) (hm : m ∈ Finset.range ((3*R^2+1).toNat+1)) :
      (m.divisors.card:ℝ) ≤ C * ((3*R^2+1:ℤ):ℝ)^η := by
    by_cases hm0 : m = 0
    · subst m; simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
      positivity
    · apply (hb m (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow (by positivity) _ hη.le
      have hh : (m:ℤ) ≤ 3*R^2+1 := by
        have := Finset.mem_range.mp hm
        omega
      exact_mod_cast hh
  have hs := Finset.exists_mem_eq_sup (s := Finset.range ((3*R^2+1).toNat+1))
    (f := fun m => m.divisors.card) (by simp : (Finset.range ((3*R^2+1).toNat+1)).Nonempty)
  obtain ⟨m, hm, he⟩ := hs
  change (((Finset.range ((3*R^2+1).toNat+1)).sup (fun m => m.divisors.card) : ℕ):ℝ) ≤ _
  rw [he]
  exact hall m hm

/-- The true all-range count with every parabolic and progression term retained. -/
theorem matrixBox_power_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R : ℤ, 3 ≤ N → 0 ≤ R →
      ((Density20261016.matrixBox N R).card:ℝ) ≤
        2*((R/N+1-(-R)/N).toNat:ℝ) +
        (((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat:ℝ) *
        (((R-1)/N+1-(-R-1)/N).toNat:ℝ) *
        (2*C*((3*R^2+1:ℤ):ℝ)^η) := by
  obtain ⟨C,hC,hb⟩ := divisorEnvelope_power_bound η hη
  refine ⟨C,hC,?_⟩
  intro N R hN hR
  have h := Density20261016.matrixBox_uniform_envelope N R hN hR
  have hh := hb R hR
  have hc : ((Density20261016.matrixBox N R).card:ℝ) ≤
      2*((R/N+1-(-R)/N).toNat:ℝ) +
      (((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat:ℝ) *
      (((R-1)/N+1-(-R-1)/N).toNat:ℝ) *
      (2*(Density20261016.divisorEnvelope R:ℝ)) := by exact_mod_cast h
  apply hc.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

end
end InitialGap.AnalyticDensity20261016
