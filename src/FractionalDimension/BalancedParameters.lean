import FractionalDimension.BalancedScales

namespace FractionalDimension.BalancedScales
open Filter

/-- The congruence-tower base can be chosen for every real target beta>2. -/
theorem base_existence {beta : ℝ} (hb : 2 < beta) :
    ∃ ell : ℕ, 0 < ell ∧ 3 < (((3 : ℕ) ^ (3 * ell) : ℕ) : ℝ) ^ (1 / (beta - 2)) := by
  have ha : 0 < beta - 2 := sub_pos.mpr hb
  have hinv : 0 < 1 / (beta - 2) := one_div_pos.mpr ha
  have hp : Tendsto (fun ell : ℕ => (27 : ℝ) ^ ell) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hr : Tendsto (fun ell : ℕ => ((27 : ℝ) ^ ell) ^ (1 / (beta - 2))) atTop atTop :=
    (tendsto_rpow_atTop hinv).comp hp
  have hevent : ∀ᶠ ell : ℕ in atTop,
      0 < ell ∧ 3 < ((27 : ℝ) ^ ell) ^ (1 / (beta - 2)) := by
    filter_upwards [eventually_gt_atTop 0, hr.eventually (eventually_gt_atTop 3)] with ell he ht
    exact ⟨he, ht⟩
  obtain ⟨ell, hell, ht⟩ := hevent.exists
  refine ⟨ell, hell, ?_⟩
  have hpower : (((3 : ℕ) ^ (3 * ell) : ℕ) : ℝ) = (27 : ℝ) ^ ell := by
    rw [Nat.cast_pow, pow_mul]
    norm_num
  rwa [hpower]

/-- The largest odd integer below lambda and its successor give the exact
adjacent odd alphabet prescribed by the manuscript. -/
theorem adjacent_odd_bracket (lambda : ℝ) (hlambda : 3 < lambda) :
    ∃ lo : ℕ, 3 ≤ lo ∧ Odd lo ∧ Odd (lo + 2) ∧
      (lo : ℝ) ≤ lambda ∧ lambda < (lo + 2 : ℕ) := by
  let k : ℕ := ⌊(lambda - 1) / 2⌋₊
  have hk : 1 ≤ k := Nat.le_floor (n := 1) (by norm_num; linarith)
  have hklo : (k : ℝ) ≤ (lambda - 1) / 2 := Nat.floor_le (by linarith)
  have hkhi : (lambda - 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨2 * k + 1, by omega, ?_, ?_, ?_, ?_⟩
  · exact ⟨k, by omega⟩
  · exact ⟨k + 1, by omega⟩
  · push_cast
    linarith
  · push_cast
    linarith

/-- An actual odd-scale recipe exists for every target beta>2, with the
congruence-tower base and the exact requested growth exponent. -/
theorem actual_balanced_parameters {beta : ℝ} (hb : 2 < beta) :
    ∃ ell lo hi : ℕ, ∃ theta : ℝ,
      0 < ell ∧ 3 ≤ lo ∧ hi = lo + 2 ∧ Odd lo ∧ Odd hi ∧
      0 ≤ theta ∧ theta ≤ 1 ∧
      growth lo hi theta ^ (beta - 2) = (((3 : ℕ) ^ (3 * ell) : ℕ) : ℝ) := by
  obtain ⟨ell, hell, hlarge⟩ := base_existence hb
  let b : ℝ := (((3 : ℕ) ^ (3 * ell) : ℕ) : ℝ)
  let lambda : ℝ := b ^ (1 / (beta - 2))
  obtain ⟨lo, hlo, hlodd, hhodd, hlambda, hlambdaHi⟩ := adjacent_odd_bracket lambda hlarge
  have hloPos : 0 < lo := lt_of_lt_of_le (by norm_num) hlo
  have horder : lo < lo + 2 := by omega
  obtain ⟨htzero, htone, hgrowth⟩ := interpolation_spec hloPos horder lambda hlambda hlambdaHi.le
  refine ⟨ell, lo, lo + 2, interpolation lo (lo + 2) lambda,
    hell, hlo, rfl, hlodd, hhodd, htzero, htone, ?_⟩
  rw [hgrowth]
  have hbpos : 0 < b := by dsimp [b]; positivity
  change (b ^ (1 / (beta - 2))) ^ (beta - 2) = b
  rw [<- Real.rpow_mul hbpos.le]
  have hcancel : (1 / (beta - 2)) * (beta - 2) = 1 :=
    div_mul_cancel₀ 1 (ne_of_gt (sub_pos.mpr hb))
  rw [hcancel, Real.rpow_one]

end FractionalDimension.BalancedScales