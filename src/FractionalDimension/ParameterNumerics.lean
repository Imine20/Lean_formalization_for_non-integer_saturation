import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option maxHeartbeats 2000000
namespace FractionalDimension.ParameterNumerics
open Filter
open scoped Topology

/-- An odd block length makes the square-root exponent an integer. -/
theorem choose_block (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < epsilon * (2*m+3) - 3/2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (3 / (2*epsilon)))
  refine ⟨m, ?_, ?_⟩
  · have : (1:ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  · have h : 3 / (2*epsilon) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*epsilon)).mp h
    nlinarith

/-- A fixed positive power of any genuine contraction is at most one half. -/
theorem choose_prepower (nu : ℝ) (hn : 0 ≤ nu) (hn1 : nu < 1) :
    ∃ c : ℕ, 0 < c ∧ nu^c ≤ 1/2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hn hn1
  obtain ⟨c, hc, hbound⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually_le_const (by norm_num : (0:ℝ)<1/2))).exists
  exact ⟨c,hc,hbound⟩

/-- Polynomial growth loses to a fixed geometric contraction, also after the
positive affine change needed for the actual cloud dimension. -/
theorem affine_geometric_decay (K : ℝ) (hK : 0 ≤ K) (m : ℕ)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun v : ℕ => (K*v+1)^m*r^v) atTop (𝓝 0) := by
  have hbase := tendsto_pow_const_mul_const_pow_of_lt_one m hr.le hr1
  have hshift := hbase.comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun v : ℕ => (K+1)^m * (((v:ℝ)+1)^m*r^v)) atTop (𝓝 0) := by
    have hh := hshift.div_const r
    have he : (fun v : ℕ => ((v:ℝ)+1)^m*r^v) =
        (fun v : ℕ => ((v+1:ℕ):ℝ)^m*r^(v+1)/r) := by
      funext v
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
    have hh' : Tendsto (fun v : ℕ => ((v:ℝ)+1)^m*r^v) atTop (𝓝 0) := by
      rw [he]
      simpa only [Function.comp_apply, zero_div] using hh
    simpa using hh'.const_mul ((K+1)^m)
  apply squeeze_zero (fun v => by positivity) _ hupper
  intro v
  calc
    (K*v+1)^m*r^v ≤ ((K+1)*((v:ℝ)+1))^m*r^v := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [show (0:ℝ) ≤ v from Nat.cast_nonneg v]
    _ = (K+1)^m * (((v:ℝ)+1)^m*r^v) := by rw [mul_pow]; ring

end FractionalDimension.ParameterNumerics

namespace FractionalDimension.ParameterNumerics
open Filter
open scoped Topology

/-- Exact cancellation of the dyadic exponential factors. -/
theorem block_identity (K : ℝ) (hK : 0 ≤ K) (m s v : ℕ) (beta C : ℝ) :
    C * (Real.sqrt (8*(K*v+1)/(2:ℝ)^v))^(2*m) * (((2:ℝ)^v)^s)^beta =
      C * 8^m * ((K*v+1)^m * (((2:ℝ)^((s:ℝ)*beta)/(2:ℝ)^m)^v)) := by
  have hE : 0 ≤ 8*(K*v+1)/(2:ℝ)^v := by positivity
  have hp : (((2:ℝ)^v)^s)^beta = ((2:ℝ)^((s:ℝ)*beta))^v := by
    rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [pow_mul, Real.sq_sqrt hE, hp, div_pow, mul_pow, div_pow]
  have hd : ((2:ℝ)^v)^m = ((2:ℝ)^m)^v := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hd]
  ring

/-- Unconditional dyadic parameter selection for every original contraction.
All integers are chosen from the numerical data alone. -/
theorem exists_parameters (epsilon nu : ℝ) (he : 0 < epsilon)
    (hn : 0 ≤ nu) (hn1 : nu < 1) (h : ℕ) :
    ∃ s c v : ℕ, 4 ≤ s ∧ 0 < c ∧ 0 < v ∧
      let q := c*v
      let l := Real.sqrt (8*((s*h*q:ℕ)+1)/(2^v:ℕ))
      0 < l ∧ l ≤ 1 ∧ nu^q ≤ l^2 ∧
      (1+(s:ℝ)+(s:ℝ)^2)*l^(s-3)*(((2^v:ℕ):ℝ)^s)^(1/2-epsilon) < 1 := by
  obtain ⟨m, hm, hmargin⟩ := choose_block epsilon he
  obtain ⟨c, hc, hhalf⟩ := choose_prepower nu hn hn1
  let s := 2*m+3
  let beta := (1/2:ℝ)-epsilon
  let K : ℝ := s*h*c
  let C : ℝ := 1+s+s^2
  let r : ℝ := (2:ℝ)^((s:ℝ)*beta)/(2:ℝ)^m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ)<2^m)).mpr
    rw [← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    dsimp [s, beta]
    push_cast at hmargin ⊢
    nlinarith
  have hlim := (affine_geometric_decay K hK m r hr hr1).const_mul (C*8^m)
  simp only [mul_zero] at hlim
  have hsmall : ∀ᶠ v : ℕ in atTop,
      C*8^m*((K*v+1)^m*r^v) < 1 := by
    simpa using hlim.eventually_lt_const (by norm_num : (0:ℝ)<1)
  have hE := (affine_geometric_decay K hK 1 (1/2) (by norm_num) (by norm_num)).const_mul 8
  simp only [mul_zero] at hE
  have hEs : ∀ᶠ v : ℕ in atTop, 8*(K*v+1)/(2:ℝ)^v ≤ 1 := by
    have hh := hE.eventually_le_const (by norm_num : (0:ℝ)<1)
    simpa only [pow_one, div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow, mul_assoc] using hh
  obtain ⟨v,hv,hEv,hSv⟩ := ((eventually_gt_atTop (0:ℕ)).and (hEs.and hsmall)).exists
  refine ⟨s,c,v,by dsimp [s]; omega,hc,hv,?_⟩
  have hdim : ((s*h*(c*v):ℕ):ℝ) = K*v := by dsimp [K]; push_cast; ring
  simp only [hdim, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have heq : 0 < 8*(K*v+1)/(2:ℝ)^v := by positivity
  refine ⟨Real.sqrt_pos.2 heq, ?_, ?_, ?_⟩
  · exact (Real.sqrt_le_one).2 hEv
  · rw [Real.sq_sqrt heq.le, pow_mul]
    calc
      (nu^c)^v ≤ (1/2:ℝ)^v := pow_le_pow_left₀ (pow_nonneg hn _) hhalf _
      _ ≤ 8*(K*v+1)/(2:ℝ)^v := by
        rw [div_pow, one_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [show (0:ℝ) ≤ K*v by positivity]
  · have hs : s-3 = 2*m := by dsimp [s]; omega
    rw [hs, block_identity K hK m s v beta C]
    exact hSv

end FractionalDimension.ParameterNumerics
