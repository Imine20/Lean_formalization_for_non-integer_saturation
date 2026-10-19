import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# The exponent obstruction for minimum intrinsic dimension

This module proves the analytic obstruction independently of any geometric or
coding theorem. Every assumption is an ordinary argument of the theorem.
-/

open Filter

namespace FractionalDimension

/-- Eventual uniform power bounds on a sequence whose size tends to infinity
force the lower-bound exponent to be at most the upper-bound exponent. -/
theorem exponent_le_of_eventually_power_bounds
    (n : ℕ → ℕ) (d : ℕ → ℝ) (p q a b : ℝ)
    (hn : Tendsto n atTop atTop) (ha : 0 < a)
    (hlower : ∀ᶠ m in atTop, a * (n m : ℝ) ^ p ≤ d m)
    (hupper : ∀ᶠ m in atTop, d m ≤ b * (n m : ℝ) ^ q) :
    p ≤ q := by
  by_contra hpq
  have hqp : q < p := lt_of_not_ge hpq
  have hnreal : Tendsto (fun m => (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hgap : Tendsto (fun m => (n m : ℝ) ^ (p - q)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hqp)).comp hnreal
  have hevent : ∀ᶠ m in atTop,
      0 < (n m : ℝ) ∧ b / a < (n m : ℝ) ^ (p - q) ∧
      a * (n m : ℝ) ^ p ≤ d m ∧ d m ≤ b * (n m : ℝ) ^ q := by
    filter_upwards [hnreal.eventually (eventually_gt_atTop 0),
      hgap.eventually (eventually_gt_atTop (b / a)), hlower, hupper]
      with m hmpos hmlarge hlo hup
    exact ⟨hmpos, hmlarge, hlo, hup⟩
  obtain ⟨m, hmpos, hmlarge, hlower_m, hupper_m⟩ := hevent.exists
  have hcombined : a * (n m : ℝ) ^ p ≤ b * (n m : ℝ) ^ q :=
    hlower_m.trans hupper_m
  have hpowpos : 0 < (n m : ℝ) ^ q := Real.rpow_pos_of_pos hmpos q
  have hbounded : (n m : ℝ) ^ (p - q) ≤ b / a := by
    rw [Real.rpow_sub hmpos, div_le_iff₀ hpowpos]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  exact (not_lt_of_ge hbounded) hmlarge

/-- The all-index version of the exponent obstruction. -/
theorem exponent_le_of_power_bounds
    (n : ℕ → ℕ) (d : ℕ → ℝ) (p q a b : ℝ)
    (hn : Tendsto n atTop atTop) (ha : 0 < a)
    (hlower : ∀ m, a * (n m : ℝ) ^ p ≤ d m)
    (hupper : ∀ m, d m ≤ b * (n m : ℝ) ^ q) : p ≤ q :=
  exponent_le_of_eventually_power_bounds n d p q a b hn ha
    (Eventually.of_forall hlower) (Eventually.of_forall hupper)

/-- The eventual code-distance bounds impose `beta ≤ s`. No finite-prefix
positivity or power-bound assumption is required. -/
theorem beta_le_of_eventually_distance_bounds
    (n : ℕ → ℕ) (d : ℕ → ℝ) (beta s : ℝ)
    (hn : Tendsto n atTop atTop) (hbeta : 2 < beta) (hs : 1 < s)
    (hlower : ∃ a > 0, ∀ᶠ m in atTop,
      a * (n m : ℝ) ^ (1 - 1 / beta) ≤ d m)
    (hupper : ∃ b > 0, ∀ᶠ m in atTop,
      d m ≤ b * (n m : ℝ) ^ (1 - 1 / s)) : beta ≤ s := by
  obtain ⟨a, ha, halower⟩ := hlower
  obtain ⟨b, _hb, hbupper⟩ := hupper
  have hpower := exponent_le_of_eventually_power_bounds n d
    (1 - 1 / beta) (1 - 1 / s) a b hn ha halower hbupper
  by_contra hbs
  have hspos : 0 < s := by linarith
  have hsbeta : s < beta := lt_of_not_ge hbs
  have hbetapos : 0 < beta := by linarith
  have hinverse : 1 / beta < 1 / s :=
    (div_lt_div_iff₀ hbetapos hspos).2 (by simpa using hsbeta)
  linarith

/-- The all-index distance bounds impose `beta ≤ s`. -/
theorem beta_le_of_distance_bounds
    (n : ℕ → ℕ) (d : ℕ → ℝ) (beta s : ℝ)
    (hn : Tendsto n atTop atTop) (hbeta : 2 < beta) (hs : 1 < s)
    (hlower : ∃ a > 0, ∀ m, a * (n m : ℝ) ^ (1 - 1 / beta) ≤ d m)
    (hupper : ∃ b > 0, ∀ m, d m ≤ b * (n m : ℝ) ^ (1 - 1 / s)) :
    beta ≤ s := by
  obtain ⟨a, ha, halower⟩ := hlower
  obtain ⟨b, hb, hbupper⟩ := hupper
  exact beta_le_of_eventually_distance_bounds n d beta s hn hbeta hs
    ⟨a, ha, Eventually.of_forall halower⟩
    ⟨b, hb, Eventually.of_forall hbupper⟩

/-- No smaller exponent can coexist with the construction's distance lower bound. -/
theorem no_smaller_dimension_distance_bound
    (n : ℕ → ℕ) (d : ℕ → ℝ) (beta s : ℝ)
    (hn : Tendsto n atTop atTop) (hbeta : 2 < beta)
    (hs : 1 < s) (hsbeta : s < beta)
    (hlower : ∃ a > 0, ∀ m, a * (n m : ℝ) ^ (1 - 1 / beta) ≤ d m) :
    ¬ (∃ b > 0, ∀ m, d m ≤ b * (n m : ℝ) ^ (1 - 1 / s)) := by
  intro hupper
  exact (not_lt_of_ge
    (beta_le_of_distance_bounds n d beta s hn hbeta hs hlower hupper)) hsbeta

end FractionalDimension
#print axioms FractionalDimension.exponent_le_of_eventually_power_bounds
#print axioms FractionalDimension.beta_le_of_eventually_distance_bounds
