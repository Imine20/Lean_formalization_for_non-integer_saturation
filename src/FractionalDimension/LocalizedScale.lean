import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! The physical-scale and explicit coefficient deductions in the localized
parameter argument. These lemmas prove the real exponent and floor arithmetic,
and do not postulate a geometric or stabilizer parameter theorem. -/

namespace FractionalDimension.LocalizedBound

/-- A positive real raised to reciprocal exponents returns the original value. -/
theorem rpow_reciprocal (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    (x ^ (1/a)) ^ a = x := by
  rw [← Real.rpow_mul hx]
  have he : (1/a)*a = 1 := by field_simp
  rw [he, Real.rpow_one]

theorem rpow_then_reciprocal (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    (x ^ a) ^ (1/a) = x := by
  rw [← Real.rpow_mul hx]
  have he : a*(1/a) = 1 := by field_simp
  rw [he, Real.rpow_one]

/-- The floor loses at most a factor two once the desired scale is at least two. -/
theorem floor_scale_bounds (eta d a : ℝ) (hscale : 2 ≤ eta*d^(1/a)) :
    (eta/2)*d^(1/a) ≤ (⌊eta*d^(1/a)⌋₊ : ℝ) ∧
      (⌊eta*d^(1/a)⌋₊ : ℝ) ≤ eta*d^(1/a) := by
  have hlo := Nat.lt_floor_add_one (eta*d^(1/a))
  have hup := Nat.floor_le (show 0 ≤ eta*d^(1/a) by linarith)
  constructor
  · nlinarith
  · exact hup

/-- The chosen physical-scale coefficient puts all six radii inside L/8. -/
theorem floor_scale_six_le (eta d a Cd L : ℝ)
    (heta : 0 ≤ eta) (ha : 0 < a) (hCd : 0 ≤ Cd) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hdUpper : d ≤ Cd*L^a)
    (hetaUpper : eta*Cd^(1/a) ≤ 1/48) :
    6*(⌊eta*d^(1/a)⌋₊ : ℝ) ≤ L/8 := by
  have hpow : d^(1/a) ≤ (Cd*L^a)^(1/a) :=
    Real.rpow_le_rpow hd hdUpper (by positivity)
  rw [Real.mul_rpow hCd (Real.rpow_nonneg hL a),
    rpow_then_reciprocal L a hL ha] at hpow
  have hfloor := Nat.floor_le (show 0 ≤ eta*d^(1/a) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpow heta
  have hcoef := mul_le_mul_of_nonneg_right hetaUpper hL
  nlinarith

/-- The uniform sphere upper constant is compatible with the distance scale. -/
theorem floor_scale_sphere_small (eta d a Cs : ℝ)
    (heta : 0 ≤ eta) (hd : 0 < d) (ha : 0 < a) (hCs : 0 ≤ Cs)
    (hetaSmall : Cs*(2*eta)^a ≤ 1/2) :
    Cs*(2*(⌊eta*d^(1/a)⌋₊ : ℝ))^a ≤ d/2 := by
  have hfloor := Nat.floor_le (show 0 ≤ eta*d^(1/a) by positivity)
  have htwo : 2*(⌊eta*d^(1/a)⌋₊ : ℝ) ≤ (2*eta)*d^(1/a) := by nlinarith
  have hpow := Real.rpow_le_rpow
    (show 0 ≤ 2*(⌊eta*d^(1/a)⌋₊ : ℝ) by positivity) htwo ha.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd.le (1/a)),
    rpow_reciprocal d a hd.le ha] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hCs
  have hcoef := mul_le_mul_of_nonneg_right hetaSmall hd.le
  nlinarith

/-- The exact factor four from flooring gives the manuscript's factor twelve
when B=3*M*(M-1). The distance power is a real power, not rounded. -/
theorem tradeoff_of_scale_bound (k n d eta a B : ℝ) (R : ℕ)
    (hk : 0 ≤ k) (hd : 0 < d) (heta : 0 < eta)
    (hR : 0 < R)
    (hfloorLower : (eta/2)*d^(1/a) ≤ (R:ℝ))
    (hbound : k ≤ B*n/(R:ℝ)^2) :
    k*d^(2/a) ≤ (4*B/eta^2)*n := by
  have hRpos : 0 < (R:ℝ) := by exact_mod_cast hR
  have hp : 0 < d^(1/a) := Real.rpow_pos_of_pos hd _
  have hsq : ((eta/2)*d^(1/a))^2 ≤ (R:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hfloorLower 2
  have hboundMul : k*(R:ℝ)^2 ≤ B*n :=
    (le_div_iff₀ (sq_pos_of_pos hRpos)).mp hbound
  have hpower : (d^(1/a))^2 = d^(2/a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 1
    ring
  have hsq' : (eta^2/4)*d^(2/a) ≤ (R:ℝ)^2 := by
    calc
      (eta^2/4)*d^(2/a) = ((eta/2)*d^(1/a))^2 := by rw [mul_pow, hpower]; ring
      _ ≤ _ := hsq
  have hmul := mul_le_mul_of_nonneg_left hsq' hk
  have heta2 : 0 < eta^2 := sq_pos_of_pos heta
  have hresult : k*d^(2/a) ≤ (4*B*n)/eta^2 := by
    apply (le_div_iff₀ heta2).mpr
    nlinarith
  calc
    _ ≤ _ := hresult
    _ = _ := by ring


/-- A single positive coefficient meets both of the manuscript's constraints. -/
theorem exists_admissible_eta (Cd Cs a : ℝ)
    (hCd : 0 < Cd) (hCs : 0 < Cs) (ha : 0 < a) :
    ∃ eta : ℝ, 0 < eta ∧
      eta ≤ 1/(48*Cd^(1/a)) ∧ Cs*(2*eta)^a ≤ 1/2 := by
  let A := 1/(48*Cd^(1/a))
  let B := (1/(2*Cs))^(1/a)/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨min A B, lt_min hA hB, min_le_left A B, ?_⟩
  have htwo : 2*min A B ≤ (1/(2*Cs))^(1/a) := by
    have h := min_le_right A B
    dsimp [B] at h
    linarith
  have hpow := Real.rpow_le_rpow
    (show 0 ≤ 2*min A B by positivity) htwo ha.le
  rw [rpow_reciprocal (1/(2*Cs)) a (by positivity) ha] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hCs.le
  have hratio : Cs*(1/(2*Cs)) = 1/2 := by field_simp
  exact hmul.trans (by rw [hratio])

theorem floor_scale_at_least_six (eta d a : ℝ)
    (hscale : 6 ≤ eta*d^(1/a)) : 6 ≤ ⌊eta*d^(1/a)⌋₊ := by
  exact Nat.le_floor (by exact_mod_cast hscale)
end FractionalDimension.LocalizedBound