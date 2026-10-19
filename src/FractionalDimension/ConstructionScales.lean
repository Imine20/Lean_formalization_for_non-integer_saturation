import FractionalDimension.Minimum

/-!
Analytic consequences of the concrete construction's scale estimates.
These are proved scalar lemmas, not an existence witness for the code family.
-/

open Filter
namespace FractionalDimension.ConstructionScales

theorem beta_mul_distance_exponent {beta : ℝ} (hb : 1 < beta) :
    beta * (1 - 1 / beta) = beta - 1 := by
  have hn : beta ≠ 0 := ne_of_gt (lt_trans zero_lt_one hb)
  field_simp

theorem distance_lower_from_size_scale
    (n d : ℕ) (L beta a B : ℝ) (hb : 1 < beta)
    (hL : 0 < L) (ha : 0 < a) (hB : 0 < B)
    (hn : (n : ℝ) ≤ B * L ^ beta)
    (hd : a * L ^ (beta - 1) ≤ (d : ℝ)) :
    (a / B ^ (1 - 1 / beta)) * (n : ℝ) ^ (1 - 1 / beta) ≤ (d : ℝ) := by
  have hbp : 0 < beta := lt_trans zero_lt_one hb
  have ht : 0 ≤ 1 - 1 / beta := by
    have hh : 1 / beta < 1 := by
      simpa using one_div_lt_one_div_of_lt zero_lt_one hb
    linarith
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn ht
  rw [Real.mul_rpow hB.le (Real.rpow_nonneg hL.le beta),
    <- Real.rpow_mul hL.le, beta_mul_distance_exponent hb] at hpow
  have hBpow : 0 < B ^ (1 - 1 / beta) := Real.rpow_pos_of_pos hB _
  have hdiv : (n : ℝ) ^ (1 - 1 / beta) / B ^ (1 - 1 / beta) ≤
      L ^ (beta - 1) :=
    (div_le_iff₀ hBpow).2 (by simpa only [mul_comm] using hpow)
  calc
    (a / B ^ (1 - 1 / beta)) * (n : ℝ) ^ (1 - 1 / beta) =
        a * ((n : ℝ) ^ (1 - 1 / beta) / B ^ (1 - 1 / beta)) := by ring
    _ ≤ a * L ^ (beta - 1) := mul_le_mul_of_nonneg_left hdiv ha.le
    _ ≤ (d : ℝ) := hd

theorem size_tends_to_infinity_from_scale
    (n : ℕ → ℕ) (L : ℕ → ℝ) (beta a : ℝ) (hb : 0 < beta) (ha : 0 < a)
    (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ m in atTop, a * (L m) ^ beta ≤ (n m : ℝ)) :
    Tendsto n atTop atTop := by
  have hp : Tendsto (fun m => (L m) ^ beta) atTop atTop :=
    (tendsto_rpow_atTop hb).comp hL
  have hscaled : Tendsto (fun m => a * (L m) ^ beta) atTop atTop :=
    hp.const_mul_atTop ha
  have hreal : Tendsto (fun m => (n m : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hn hscaled
  apply tendsto_atTop.2
  intro b
  filter_upwards [hreal.eventually (eventually_ge_atTop (b : ℝ))] with m hm
  exact_mod_cast hm

theorem eventual_distance_lower_from_size_scale
    (n d : ℕ → ℕ) (L : ℕ → ℝ) (beta a B : ℝ) (hb : 1 < beta)
    (ha : 0 < a) (hB : 0 < B)
    (hL : ∀ᶠ m in atTop, 0 < L m)
    (hn : ∀ᶠ m in atTop, (n m : ℝ) ≤ B * (L m) ^ beta)
    (hd : ∀ᶠ m in atTop, a * (L m) ^ (beta - 1) ≤ (d m : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop,
      c * (n m : ℝ) ^ (1 - 1 / beta) ≤ (d m : ℝ) := by
  refine ⟨a / B ^ (1 - 1 / beta), div_pos ha (Real.rpow_pos_of_pos hB _), ?_⟩
  filter_upwards [hL, hn, hd] with m hLm hnm hdm
  exact distance_lower_from_size_scale (n m) (d m) (L m) beta a B hb hLm ha hB hnm hdm

theorem group_count_size_scale
    (M L beta a B : ℝ) (hL : 0 < L) (hB : 0 ≤ B)
    (hML : M ≤ a * L ^ (beta - 2)) :
    B * M * L ^ (2 : ℕ) ≤ (B * a) * L ^ beta := by
  have hp : L ^ (beta - 2) * L ^ (2 : ℕ) = L ^ beta := by
    rw [<- Real.rpow_natCast, <- Real.rpow_add hL]
    congr 1
    norm_num
  calc
    B * M * L ^ (2 : ℕ) ≤ B * (a * L ^ (beta - 2)) * L ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hML hB) (sq_nonneg L)
    _ = (B * a) * L ^ beta := by rw [<- hp]; ring

theorem group_count_distance_scale
    (M L beta a D : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (hML : a * L ^ (beta - 2) ≤ M) :
    (D * a) * L ^ (beta - 1) ≤ D * M * L := by
  have hp : L ^ (beta - 2) * L = L ^ (beta - 1) := by
    calc
      L ^ (beta - 2) * L = L ^ (beta - 2) * L ^ (1 : ℝ) := by simp only [Real.rpow_one]
      _ = L ^ ((beta - 2) + 1) := (Real.rpow_add hL _ _).symm
      _ = L ^ (beta - 1) := by congr 1; ring
  calc
    (D * a) * L ^ (beta - 1) = D * (a * L ^ (beta - 2)) * L := by rw [<- hp]; ring
    _ ≤ D * M * L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hML hD) hL.le

end FractionalDimension.ConstructionScales