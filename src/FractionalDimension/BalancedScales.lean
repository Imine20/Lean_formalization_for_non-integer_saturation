import FractionalDimension.ConstructionScales

/-! The actual balanced odd scale recipe, using floor increments and integer products. -/
namespace FractionalDimension.BalancedScales

noncomputable def count (theta : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) * theta⌋₊
noncomputable def increment (theta : ℝ) (m : ℕ) : ℕ := count theta (m + 1) - count theta m
noncomputable def factor (lo hi : ℕ) (theta : ℝ) (m : ℕ) : ℕ :=
  if increment theta m = 1 then hi else lo
noncomputable def scale (lo hi : ℕ) (theta : ℝ) (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, factor lo hi theta i

@[simp] theorem count_zero (theta : ℝ) : count theta 0 = 0 := by simp [count]

theorem count_le {theta : ℝ} (ht : theta ≤ 1) (m : ℕ) : count theta m ≤ m := by
  have hh : (m : ℝ) * theta ≤ (m : ℝ) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  have h := Nat.floor_mono hh
  simpa only [count, Nat.floor_natCast] using h

theorem count_succ_cases {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1) (m : ℕ) :
    count theta (m + 1) = count theta m ∨ count theta (m + 1) = count theta m + 1 := by
  have hlo : (m : ℝ) * theta ≤ ((m + 1 : ℕ) : ℝ) * theta := by push_cast; nlinarith
  have hup : ((m + 1 : ℕ) : ℝ) * theta ≤ (m : ℝ) * theta + 1 := by push_cast; nlinarith
  have h1 := Nat.floor_mono hlo
  have h2 := Nat.floor_mono hup
  rw [Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg m) hzero)] at h2
  change count theta m ≤ count theta (m + 1) at h1
  change count theta (m + 1) ≤ count theta m + 1 at h2
  omega

theorem increment_zero_or_one {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1) (m : ℕ) :
    increment theta m = 0 ∨ increment theta m = 1 := by
  rcases count_succ_cases hzero hone m with h | h <;> simp [increment, h]

@[simp] theorem scale_zero (lo hi : ℕ) (theta : ℝ) : scale lo hi theta 0 = 1 := by simp [scale]

theorem scale_succ (lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    scale lo hi theta (m + 1) = scale lo hi theta m * factor lo hi theta m :=
  Finset.prod_range_succ _ _

/-- The floor increment recipe has precisely the intended number of high factors. -/
theorem scale_formula (lo hi : ℕ) {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1)
    (m : ℕ) : scale lo hi theta m = lo ^ (m - count theta m) * hi ^ count theta m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [scale_succ, ih]
    have hcount := count_le hone m
    rcases count_succ_cases hzero hone m with hstep | hstep
    · have he : increment theta m = 0 := by simp [increment, hstep]
      have hsub : m + 1 - count theta (m + 1) = (m - count theta m) + 1 := by rw [hstep]; omega
      rw [hsub, hstep]
      simp only [factor, he, Nat.zero_ne_one, if_false, pow_succ]
      ring
    · have he : increment theta m = 1 := by simp [increment, hstep]
      have hsub : m + 1 - count theta (m + 1) = m - count theta m := by rw [hstep]; omega
      rw [hsub, hstep]
      simp only [factor, he, if_true, pow_succ]
      ring

theorem scale_pos {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi) (theta : ℝ) (m : ℕ) :
    0 < scale lo hi theta m := by
  apply Finset.prod_pos
  intro i hiI
  unfold factor
  split_ifs <;> assumption

theorem scale_odd {lo hi : ℕ} (hlo : Odd lo) (hhi : Odd hi) (theta : ℝ) (m : ℕ) :
    Odd (scale lo hi theta m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [scale_succ]
    apply ih.mul
    unfold factor
    split_ifs <;> assumption

/-- Exact logarithm formula for the integer product, before any asymptotic argument. -/
theorem log_scale {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1) (m : ℕ) :
    Real.log (scale lo hi theta m : ℝ) =
      (m : ℝ) * Real.log lo + (count theta m : ℝ) * (Real.log hi - Real.log lo) := by
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  rw [scale_formula lo hi hzero hone, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (ne_of_gt (pow_pos hloR _)) (ne_of_gt (pow_pos hhiR _)),
    Real.log_pow, Real.log_pow, Nat.cast_sub (count_le hone m)]
  ring

noncomputable def growth (lo hi : ℕ) (theta : ℝ) : ℝ :=
  Real.exp ((1 - theta) * Real.log lo + theta * Real.log hi)

theorem growth_pos (lo hi : ℕ) (theta : ℝ) : 0 < growth lo hi theta := Real.exp_pos _

/-- Uniform bounded discrepancy for every prefix of the actual odd-product recipe. -/
theorem prefix_bounds {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi) (horder : lo ≤ hi)
    {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1) (m : ℕ) :
    ((lo : ℝ) / hi) * growth lo hi theta ^ (m : ℝ) ≤ (scale lo hi theta m : ℝ) ∧
      (scale lo hi theta m : ℝ) ≤ growth lo hi theta ^ (m : ℝ) := by
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hscaleR : (0 : ℝ) < scale lo hi theta m := by exact_mod_cast scale_pos hlo hhi theta m
  have hlogdiff : 0 ≤ Real.log (hi : ℝ) - Real.log (lo : ℝ) := by
    have hh : (lo : ℝ) ≤ hi := by exact_mod_cast horder
    exact sub_nonneg.mpr (Real.log_le_log hloR hh)
  have hflo : (count theta m : ℝ) ≤ (m : ℝ) * theta := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hzero)
  have hfhi : (m : ℝ) * theta ≤ (count theta m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hpup := mul_le_mul_of_nonneg_right hflo hlogdiff
  have hplow := mul_le_mul_of_nonneg_right (show (m : ℝ) * theta - 1 ≤ (count theta m : ℝ) by linarith) hlogdiff
  have hg := growth_pos lo hi theta
  constructor
  · apply (Real.log_le_log_iff (mul_pos (div_pos hloR hhiR) (Real.rpow_pos_of_pos hg _)) hscaleR).mp
    rw [Real.log_mul (ne_of_gt (div_pos hloR hhiR)) (ne_of_gt (Real.rpow_pos_of_pos hg _)),
      Real.log_div (ne_of_gt hloR) (ne_of_gt hhiR), Real.log_rpow hg, log_scale hlo hhi hzero hone,
      growth, Real.log_exp]
    nlinarith only [hplow]
  · apply (Real.log_le_log_iff hscaleR (Real.rpow_pos_of_pos hg _)).mp
    rw [Real.log_rpow hg, log_scale hlo hhi hzero hone, growth, Real.log_exp]
    nlinarith only [hpup]

noncomputable def interpolation (lo hi : ℕ) (lambda : ℝ) : ℝ :=
  (Real.log lambda - Real.log lo) / (Real.log hi - Real.log lo)

/-- The manuscript's logarithmic interpolation has an admissible floor slope
and realizes exactly the requested real growth factor. -/
theorem interpolation_spec {lo hi : ℕ} (hlo : 0 < lo) (horder : lo < hi)
    (lambda : ℝ) (hlambda : (lo : ℝ) ≤ lambda) (hlambdaHi : lambda ≤ hi) :
    0 ≤ interpolation lo hi lambda ∧ interpolation lo hi lambda ≤ 1 ∧
      growth lo hi (interpolation lo hi lambda) = lambda := by
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (lo : ℝ) < hi := by exact_mod_cast horder
  have hlambdaPos : 0 < lambda := hloR.trans_le hlambda
  have hden : 0 < Real.log (hi : ℝ) - Real.log (lo : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hloR hhiR)
  have hnum : 0 ≤ Real.log lambda - Real.log (lo : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hloR hlambda)
  have hupper : Real.log lambda - Real.log (lo : ℝ) ≤ Real.log hi - Real.log lo :=
    sub_le_sub_right (Real.log_le_log hlambdaPos hlambdaHi) _
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hupper, ?_⟩
  have hproduct : interpolation lo hi lambda * (Real.log hi - Real.log lo) =
      Real.log lambda - Real.log lo := div_mul_cancel₀ _ (ne_of_gt hden)
  unfold growth
  have hexponent : (1 - interpolation lo hi lambda) * Real.log lo +
      interpolation lo hi lambda * Real.log hi = Real.log lambda := by
    nlinarith only [hproduct]
  rw [hexponent, Real.exp_log hlambdaPos]

/-- Every actual suffix has the same uniform discrepancy constant as prefixes,
independently of the two cutoff indices. -/
theorem suffix_ratio_bounds {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi) (horder : lo ≤ hi)
    {theta : ℝ} (hzero : 0 ≤ theta) (hone : theta ≤ 1) (m k : ℕ) :
    ((lo : ℝ) / hi) * growth lo hi theta ^ ((m : ℝ) - k) ≤
        (scale lo hi theta m : ℝ) / scale lo hi theta k ∧
      (scale lo hi theta m : ℝ) / scale lo hi theta k ≤
        (1 / ((lo : ℝ) / hi)) * growth lo hi theta ^ ((m : ℝ) - k) := by
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hc : 0 < (lo : ℝ) / hi := div_pos hloR hhiR
  have hg := growth_pos lo hi theta
  have hgk : 0 < growth lo hi theta ^ (k : ℝ) := Real.rpow_pos_of_pos hg _
  have hgm : 0 < growth lo hi theta ^ (m : ℝ) := Real.rpow_pos_of_pos hg _
  have hsk : (0 : ℝ) < scale lo hi theta k := by exact_mod_cast scale_pos hlo hhi theta k
  obtain ⟨hmlow, hmup⟩ := prefix_bounds hlo hhi horder hzero hone m
  obtain ⟨hklow, hkup⟩ := prefix_bounds hlo hhi horder hzero hone k
  rw [Real.rpow_sub hg]
  constructor
  · rw [<- mul_div_assoc]
    apply (div_le_div_iff₀ hgk hsk).2
    calc
      ((lo : ℝ) / hi * growth lo hi theta ^ (m : ℝ)) * scale lo hi theta k ≤
          ((lo : ℝ) / hi * growth lo hi theta ^ (m : ℝ)) * growth lo hi theta ^ (k : ℝ) :=
        mul_le_mul_of_nonneg_left hkup (mul_nonneg hc.le hgm.le)
      _ ≤ (scale lo hi theta m : ℝ) * growth lo hi theta ^ (k : ℝ) :=
        mul_le_mul_of_nonneg_right hmlow hgk.le
  · have hrewrite : (1 / ((lo : ℝ) / hi)) *
        (growth lo hi theta ^ (m : ℝ) / growth lo hi theta ^ (k : ℝ)) =
        growth lo hi theta ^ (m : ℝ) / (((lo : ℝ) / hi) * growth lo hi theta ^ (k : ℝ)) := by ring
    rw [hrewrite]
    apply (div_le_div_iff₀ hsk (mul_pos hc hgk)).2
    calc
      (scale lo hi theta m : ℝ) * ((lo : ℝ) / hi * growth lo hi theta ^ (k : ℝ)) ≤
          growth lo hi theta ^ (m : ℝ) * ((lo : ℝ) / hi * growth lo hi theta ^ (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hmup (mul_nonneg hc.le hgk.le)
      _ ≤ growth lo hi theta ^ (m : ℝ) * scale lo hi theta k :=
        mul_le_mul_of_nonneg_left hklow hgm.le
end FractionalDimension.BalancedScales