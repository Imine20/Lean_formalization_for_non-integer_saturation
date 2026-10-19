import SmallBias.Existence
open scoped BigOperators
namespace SmallBias
/-- Integer Walsh signs, suitable for a finite exact certificate. -/
def chiZ {n : ℕ} (u x : Bits n) : ℤ := if (∑ j, u j * x j)=0 then 1 else -1
lemma chiZ_cast {n : ℕ} (u x : Bits n) : (chiZ u x : ℝ) = chi u x := by
  unfold chiZ chi sign
  split_ifs <;> norm_num

def Certificate {n N : ℕ} (a : Fin N → Bits n) : Prop :=
  ∀ u : Bits n, u≠0 → (∑ i, chiZ u (a i))^2 ≤ (8:ℤ)*(n+1)*N

instance certificateDecidable {n N : ℕ} (a : Fin N → Bits n) : Decidable (Certificate a) :=
  inferInstanceAs (Decidable (∀ u : Bits n, u≠0 →
    (∑ i, chiZ u (a i))^2 ≤ (8:ℤ)*(n+1)*N))

lemma certificate_iff {n N : ℕ} (a : Fin N → Bits n) :
    Certificate a ↔ ∀ u : Bits n, u≠0 → (biasSum a u)^2 ≤ 8*(n+1)*N := by
  have hc (u : Bits n) : ((∑ i, chiZ u (a i) : ℤ) : ℝ) = biasSum a u := by
    simp [biasSum, chiZ_cast]
  unfold Certificate
  constructor
  · intro h u hu
    have hh := h u hu
    have hh' : (((∑ i, chiZ u (a i))^2 : ℤ) : ℝ) ≤ ((8:ℤ)*(n+1)*N : ℤ) := by
      exact_mod_cast hh
    simpa only [Int.cast_pow, hc, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_natCast, Int.cast_one] using hh'
  · intro h u hu
    have hh := h u hu
    rw [← hc u] at hh
    exact_mod_cast hh

theorem exists_certificate (n N : ℕ) (hN : 0<N) :
    ∃ a : Fin N → Bits n, Certificate a := by
  obtain ⟨a,ha⟩ := exists_bias n N hN
  exact ⟨a,(certificate_iff a).mpr ha⟩

/-- The exhaustive finite exact search space is nonempty. -/
theorem search_nonempty (n N : ℕ) (hN : 0<N) :
    (Finset.univ.filter (fun a : Fin N → Bits n => Certificate a)).Nonempty := by
  obtain ⟨a,ha⟩ := exists_certificate n N hN
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩⟩

lemma certificate_spectral {n N : ℕ} (a : Fin N → Bits n) (hN : 0<N)
    (ha : Certificate a) (f : Bits n → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, (cayley a f x)^2 ≤ (8*(n+1)/(N:ℝ)) * ∑ x, (f x)^2 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (ne_of_gt hN)
  apply spectral_of_bias a hN (8*(n+1)/(N:ℝ)) (by positivity) _ f hf
  intro u hu
  have h := (certificate_iff a).mp ha u hu
  convert h using 1
  field_simp

/-- The requested all-dimension, positive-occurrence-count existence and real spectral theorem. -/
theorem exists_auxiliary (n N : ℕ) (hN : 0<N) :
    ∃ a : Fin N → Bits n, Certificate a ∧
      ∀ f : Bits n → ℝ, (∑ x, f x)=0 →
        ∑ x, (cayley a f x)^2 ≤ (8*(n+1)/(N:ℝ))*∑ x, (f x)^2 := by
  obtain ⟨a,ha⟩ := exists_certificate n N hN
  exact ⟨a,ha,fun f hf => certificate_spectral a hN ha f hf⟩

theorem exists_power_two_auxiliary (n k : ℕ) :
    ∃ a : Fin (2^k) → Bits n, Certificate a ∧
      ∀ f : Bits n → ℝ, (∑ x, f x)=0 →
        ∑ x, (cayley a f x)^2 ≤ (8*(n+1)/(2^k:ℕ))*∑ x, (f x)^2 :=
  exists_auxiliary n (2^k) (by positivity)

lemma occurrence_inverse {n N : ℕ} (a : Fin N → Bits n) (i : Fin N) (x : Bits n) :
    (x+a i)+a (id i) = x := by
  change (x+a i)+a i=x
  rw [add_assoc, bits_add_self, add_zero]

lemma self_inverse {n : ℕ} (x : Bits n) : -x=x := by
  have h := bits_add_self x
  exact neg_eq_of_add_eq_zero_left h
end SmallBias
