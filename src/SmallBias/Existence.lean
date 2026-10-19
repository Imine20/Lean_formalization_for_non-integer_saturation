import SmallBias.Spectral
open scoped BigOperators
namespace SmallBias
lemma exp_sign (t : ℝ) {n : ℕ} (u x : Bits n) :
    Real.exp (t * chi u x) = Real.cosh t + chi u x * Real.sinh t := by
  rcases chi_cases u x with h | h <;>
    rw [h] <;> simp [Real.cosh_eq, Real.sinh_eq] <;> ring

lemma sum_exp_chi {n : ℕ} (u : Bits n) (hu : u ≠ 0) (t : ℝ) :
    ∑ x, Real.exp (t * chi u x) = (Fintype.card (Bits n) : ℝ) * Real.cosh t := by
  simp_rw [exp_sign]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_chi_eq_zero u hu]
  simp

lemma sum_exp_bias {n N : ℕ} (u : Bits n) (hu : u ≠ 0) (t : ℝ) :
    ∑ a : Fin N → Bits n, Real.exp (t * biasSum a u) =
      (Fintype.card (Bits n) : ℝ)^N * (Real.cosh t)^N := by
  unfold biasSum
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Bits n) => Real.exp (t * chi u x))]
  simp only [sum_exp_chi u hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_pow _ _ _

lemma sum_exp_bias_le {n N : ℕ} (u : Bits n) (hu : u ≠ 0) (t : ℝ) :
    ∑ a : Fin N → Bits n, Real.exp (t * biasSum a u) ≤
      (Fintype.card (Fin N → Bits n) : ℝ) * Real.exp (N*t^2/2) := by
  rw [sum_exp_bias u hu]
  have hc : 0 ≤ Real.cosh t := by rw [Real.cosh_eq]; positivity
  have h := pow_le_pow_left₀ hc (Real.cosh_le_exp_half_sq t) N
  have he : (Real.exp (t^2/2))^N = Real.exp (N*t^2/2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at h
  simpa [Fintype.card_fun, Nat.cast_pow] using
    mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg (Fintype.card (Bits n)) : (0:ℝ) ≤ Fintype.card (Bits n)) N)

noncomputable def potential {n N : ℕ} (t : ℝ) (a : Fin N → Bits n) : ℝ :=
  ∑ u : Bits n, if u=0 then 0 else
    Real.exp (t*biasSum a u) + Real.exp (-t*biasSum a u)

lemma sum_potential_le (n N : ℕ) (t : ℝ) :
    ∑ a : Fin N → Bits n, potential t a ≤
      (Fintype.card (Fin N → Bits n) : ℝ) *
        (2 * (2:ℝ)^n * Real.exp (N*t^2/2)) := by
  classical
  unfold potential
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u : Bits n, (Fintype.card (Fin N → Bits n) : ℝ) *
          (2*Real.exp (N*t^2/2)) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases hz : u=0
      · simp only [hz, if_true, Finset.sum_const_zero]
        positivity
      · simp only [hz, if_false, Finset.sum_add_distrib]
        have h1 := sum_exp_bias_le (N:=N) u hz t
        have h2 := sum_exp_bias_le (N:=N) u hz (-t)
        have ht : (-t)^2 = t^2 := by ring
        rw [ht] at h2
        linarith
    _ = _ := by simp; ring

lemma exists_potential_lt (n N : ℕ) (t R : ℝ)
    (h : 2*(2:ℝ)^n * Real.exp (N*t^2/2) < R) :
    ∃ a : Fin N → Bits n, potential t a < R := by
  classical
  by_contra! hn
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hn a)
  have hc : (0:ℝ) < Fintype.card (Fin N → Bits n) := by exact_mod_cast Fintype.card_pos
  have hp := sum_potential_le n N t
  have hm := mul_lt_mul_of_pos_left h hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

lemma individual_le_potential {n N : ℕ} (a : Fin N → Bits n) (u : Bits n)
    (hu : u≠0) (t : ℝ) :
    Real.exp (t*biasSum a u) ≤ potential t a ∧
      Real.exp (-t*biasSum a u) ≤ potential t a := by
  classical
  have hnon (v : Bits n) : 0 ≤ if v=0 then (0:ℝ) else
      Real.exp (t*biasSum a v) + Real.exp (-t*biasSum a v) := by
    split_ifs
    · exact le_rfl
    · positivity
  have hs := Finset.single_le_sum (fun v _ => hnon v) (Finset.mem_univ u)
  simp only [hu, if_false] at hs
  change Real.exp (t*biasSum a u) + Real.exp (-t*biasSum a u) ≤ potential t a at hs
  constructor <;> linarith [Real.exp_pos (t*biasSum a u), Real.exp_pos (-t*biasSum a u)]
lemma exponential_budget (n : ℕ) :
    2*(2:ℝ)^n * Real.exp (4*(n+1)) < Real.exp (8*(n+1)) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1:ℝ)
    linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 (n+1)
  have he : (Real.exp 1)^(n+1) = Real.exp (n+1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he] at hp
  have hpow : 2*(2:ℝ)^n = (2:ℝ)^(n+1) := by rw [pow_succ]; ring
  rw [hpow]
  calc
    _ ≤ Real.exp (n+1) * Real.exp (4*(n+1)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp (5*(n+1)) := by rw [← Real.exp_add]; congr 1; ring
    _ < _ := Real.exp_lt_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

/-- Actual simultaneous small bias for a finite occurrence tuple. -/
theorem exists_bias (n N : ℕ) (hN : 0<N) :
    ∃ a : Fin N → Bits n, ∀ u : Bits n, u≠0 →
      (biasSum a u)^2 ≤ 8*(n+1)*N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let r : ℝ := Real.sqrt (8*(n+1)*N)
  let t : ℝ := r/N
  have hr : 0<r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = 8*(n+1)*N := Real.sq_sqrt (by positivity)
  have ht : 0<t := div_pos hr hn
  have htr : t*r = 8*(n+1) := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (ne_of_gt hn)).2
    nlinarith [hr2]
  have ht2 : (N:ℝ)*t^2/2 = 4*(n+1) := by
    dsimp [t]
    field_simp
    nlinarith [hr2]
  have hb : 2*(2:ℝ)^n * Real.exp ((N:ℝ)*t^2/2) < Real.exp (8*(n+1)) := by
    rw [ht2]; exact exponential_budget n
  obtain ⟨a,ha⟩ := exists_potential_lt n N t (Real.exp (8*(n+1))) hb
  refine ⟨a, fun u hu => ?_⟩
  obtain ⟨hp,hm⟩ := individual_le_potential a u hu t
  have hp' := Real.exp_lt_exp.mp (lt_of_le_of_lt hp ha)
  have hm' := Real.exp_lt_exp.mp (lt_of_le_of_lt hm ha)
  have hupp : biasSum a u < r := by
    apply (mul_lt_mul_iff_right₀ ht).mp
    rw [htr]
    exact hp'
  have hlow : -r < biasSum a u := by
    have hh : -biasSum a u < r := by
      apply (mul_lt_mul_iff_right₀ ht).mp
      rw [htr]
      nlinarith [hm']
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hupp.le) (show 0 ≤ r+biasSum a u by linarith)]
end SmallBias
