import FractionalDimension.LocalizedBalls
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact shells-to-balls summation with the manuscript constants

The graph balls and spheres are the actual definitions in LocalizedBalls.
The cardinality decomposition and real-power sum comparisons are proved;
no ball-growth assumption or integration inequality is an input.
-/

open scoped BigOperators
open FractionalDimension.LocalizedBound

namespace FractionalDimension.ShellsToBalls

/-- Consecutive layers are disjoint in the actual integer graph metric. -/
theorem ball_sphere_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin n) (r : ℕ) : Disjoint (ball G q r) (sphere G q (r+1)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hs
  have hle := (mem_ball G q v r).mp hv
  have heq := (mem_sphere G q v (r+1)).mp hs
  omega

/-- Exact cardinality recurrence; it does not differentiate approximate ball bounds. -/
theorem ball_card_succ {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin n) (r : ℕ) :
    (ball G q (r+1)).card = (ball G q r).card + (sphere G q (r+1)).card := by
  classical
  rw [ball_succ, Finset.card_union_of_disjoint (ball_sphere_disjoint G q r)]

/-- Every connected finite graph has exactly the center plus all positive shells. -/
theorem ball_card_eq_one_add_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (q : Fin n) (t : ℕ) :
    (ball G q t).card = 1 + ∑ s ∈ Finset.Icc 1 t, (sphere G q s).card := by
  induction t with
  | zero => simp [ball_zero G hG q]
  | succ t ih =>
    rw [ball_card_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    omega

theorem ball_card_real_eq_one_add_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (q : Fin n) (t : ℕ) :
    ((ball G q t).card : ℝ) =
      1 + ∑ s ∈ Finset.Icc 1 t, ((sphere G q s).card : ℝ) := by
  exact_mod_cast ball_card_eq_one_add_sum G hG q t

/-- Exact reindexing between the positive shells and a zero-based finite sum. -/
theorem sum_Icc_eq_sum_range_add_one (f : ℕ → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.Icc 1 t, f s) = ∑ i ∈ Finset.range t, f (i+1) := by
  symm
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i _ j _ heq
    dsimp at heq
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    refine ⟨s-1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · dsimp
      omega
  · intro i _
    rfl

noncomputable def powerSum (beta : ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (beta-1)

/-- Integrating the increasing power below its right-endpoint samples proves
exactly the lower constant 1/beta, at every radius including zero. -/
theorem power_sum_lower (beta : ℝ) (hbeta : 1 < beta) (t : ℕ) :
    (t : ℝ) ^ beta / beta ≤ powerSum beta t := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ (beta-1))
      (Set.Icc 0 (0 + (t : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow hx.1 hxy (by linarith)
  have hcompare := MonotoneOn.integral_le_sum (x₀ := 0) (a := t) hmono
  have hintegral := integral_rpow (a := (0 : ℝ)) (b := (t : ℝ))
    (r := beta-1) (Or.inl (by linarith))
  have hexp : beta - 1 + 1 = beta := by ring
  have hbne : beta ≠ 0 := by linarith
  rw [hexp] at hintegral
  simp only [Real.zero_rpow hbne, sub_zero] at hintegral
  rw [powerSum, sum_Icc_eq_sum_range_add_one]
  simpa only [zero_add, hintegral] using hcompare

/-- Integrating left-endpoint samples above the sum and using t+1 <= 2t
proves the exact printed upper coefficient 2^beta/beta. -/
theorem power_sum_upper (beta : ℝ) (hbeta : 1 < beta) (t : ℕ) (ht : 1 ≤ t) :
    powerSum beta t ≤ ((2 : ℝ) ^ beta / beta) * (t : ℝ) ^ beta := by
  have hbpos : 0 < beta := by linarith
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hmono : MonotoneOn (fun x : ℝ => x ^ (beta-1))
      (Set.Icc 1 (1 + (t : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow (by linarith [hx.1]) hxy (by linarith)
  have hcompare := MonotoneOn.sum_le_integral (x₀ := 1) (a := t) hmono
  have hintegral := integral_rpow (a := (1 : ℝ))
    (b := 1 + (t : ℝ)) (r := beta-1) (Or.inl (by linarith))
  have hexp : beta - 1 + 1 = beta := by ring
  rw [hexp] at hintegral
  simp only [Real.one_rpow] at hintegral
  have hsum : powerSum beta t ≤ ((1 + (t : ℝ)) ^ beta - 1) / beta := by
    rw [powerSum, sum_Icc_eq_sum_range_add_one]
    rw [hintegral] at hcompare
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hcompare
  have hcoord : 1 + (t : ℝ) ≤ 2 * (t : ℝ) := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hpow := Real.rpow_le_rpow (by linarith [htpos] : (0 : ℝ) ≤ 1 + t)
    hcoord hbpos.le
  calc
    powerSum beta t ≤ ((1 + (t : ℝ)) ^ beta - 1) / beta := hsum
    _ ≤ (1 + (t : ℝ)) ^ beta / beta := by
      apply div_le_div_of_nonneg_right _ hbpos.le
      linarith
    _ ≤ (2 * (t : ℝ)) ^ beta / beta :=
      div_le_div_of_nonneg_right hpow hbpos.le
    _ = ((2 : ℝ) ^ beta / beta) * (t : ℝ) ^ beta := by
      rw [Real.mul_rpow (by norm_num) htpos.le]
      ring

/-- The exact displayed manuscript constants follow from actual sphere counts.
The hypotheses involve no ball-growth bound and remain uniform in all centers. -/
theorem balls_of_sphere_power_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (beta cs Cs : ℝ) (T : ℕ)
    (hbeta : 1 < beta) (hcs : 0 < cs) (hCs : 0 < Cs)
    (hlower : ∀ q s, 1 ≤ s → s ≤ T →
      cs * (s : ℝ) ^ (beta-1) ≤ ((sphere G q s).card : ℝ))
    (hupper : ∀ q s, 1 ≤ s → s ≤ T →
      ((sphere G q s).card : ℝ) ≤ Cs * (s : ℝ) ^ (beta-1)) :
    0 < cs / beta ∧ 0 < 1 + (2 : ℝ) ^ beta * Cs / beta ∧
      ∀ q t, 1 ≤ t → t ≤ T →
        (cs / beta) * (t : ℝ) ^ beta ≤ ((ball G q t).card : ℝ) ∧
        ((ball G q t).card : ℝ) ≤
          (1 + (2 : ℝ) ^ beta * Cs / beta) * (t : ℝ) ^ beta := by
  have hbpos : 0 < beta := by linarith
  refine ⟨div_pos hcs hbpos, by positivity, ?_⟩
  intro q t ht htT
  have hsumlower : cs * powerSum beta t ≤
      ∑ s ∈ Finset.Icc 1 t, ((sphere G q s).card : ℝ) := by
    rw [powerSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
    exact hlower q s hs1 (hst.trans htT)
  have hsumupper : (∑ s ∈ Finset.Icc 1 t, ((sphere G q s).card : ℝ)) ≤
      Cs * powerSum beta t := by
    rw [powerSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
    exact hupper q s hs1 (hst.trans htT)
  constructor
  · have hp := mul_le_mul_of_nonneg_left (power_sum_lower beta hbeta t) hcs.le
    calc
      (cs / beta) * (t : ℝ) ^ beta = cs * ((t : ℝ) ^ beta / beta) := by ring
      _ ≤ cs * powerSum beta t := hp
      _ ≤ ∑ s ∈ Finset.Icc 1 t, ((sphere G q s).card : ℝ) := hsumlower
      _ ≤ ((ball G q t).card : ℝ) := by
        rw [ball_card_real_eq_one_add_sum G hG q t]
        linarith
  · have hp := mul_le_mul_of_nonneg_left (power_sum_upper beta hbeta t ht) hCs.le
    have htone : (1 : ℝ) ≤ (t : ℝ) ^ beta :=
      Real.one_le_rpow (by exact_mod_cast ht) hbpos.le
    calc
      ((ball G q t).card : ℝ) =
          1 + ∑ s ∈ Finset.Icc 1 t, ((sphere G q s).card : ℝ) :=
        ball_card_real_eq_one_add_sum G hG q t
      _ ≤ 1 + Cs * powerSum beta t := add_le_add_left hsumupper 1
      _ ≤ 1 + Cs * (((2 : ℝ) ^ beta / beta) * (t : ℝ) ^ beta) :=
        add_le_add_left hp 1
      _ = 1 + ((2 : ℝ) ^ beta * Cs / beta) * (t : ℝ) ^ beta := by ring
      _ ≤ (t : ℝ) ^ beta + ((2 : ℝ) ^ beta * Cs / beta) * (t : ℝ) ^ beta :=
        add_le_add_right htone _
      _ = (1 + (2 : ℝ) ^ beta * Cs / beta) * (t : ℝ) ^ beta := by ring

end FractionalDimension.ShellsToBalls

#print axioms FractionalDimension.ShellsToBalls.ball_card_eq_one_add_sum
#print axioms FractionalDimension.ShellsToBalls.power_sum_lower
#print axioms FractionalDimension.ShellsToBalls.power_sum_upper
#print axioms FractionalDimension.ShellsToBalls.balls_of_sphere_power_bounds