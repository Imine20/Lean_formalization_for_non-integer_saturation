import FractionalDimension.ExternalInputs

namespace FractionalDimension

/-- A discrete radius for the separator construction, or a uniform estimate
justifying the whole-set cut for the bounded-cardinality cases. -/
theorem separator_scale_exists (s D K : ℝ) (hs : 1 < s) (hD : 0 < D) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℕ,
      (a : ℝ) ≤ B * (a : ℝ) ^ (1 - 1 / s) ∨
      ∃ R : ℕ, 1 ≤ R ∧ 3 * D * (2 * (R : ℝ)) ^ s ≤ (a : ℝ) ∧
        K * (a : ℝ) / (R : ℝ) ≤ B * (a : ℝ) ^ (1 - 1 / s) := by
  have hspos : 0 < s := lt_trans zero_lt_one hs
  have hinv : 0 < 1 / s := one_div_pos.mpr hspos
  have he : 0 < 1 - 1 / s := by
    have hh : 1 / s < 1 := by simpa using one_div_lt_one_div_of_lt zero_lt_one hs
    linarith
  let A := 3 * D * (2 : ℝ) ^ s
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) hD) (Real.rpow_pos_of_pos (by norm_num) _)
  let H := A * (2 : ℝ) ^ s
  have hH : 0 < H := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  let cost := 2 * K * A ^ (1 / s)
  have hcost : 0 < cost := mul_pos (mul_pos (by norm_num) hK) (Real.rpow_pos_of_pos hA _)
  let B := max H cost
  have hB : 0 < B := lt_of_lt_of_le hH (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro a
  by_cases hsmall : (a : ℝ) ≤ H
  · left
    by_cases hazero : a = 0
    · subst a
      simpa only [Nat.cast_zero] using (mul_nonneg hB.le (Real.rpow_nonneg (le_refl (0 : ℝ)) (1 - 1 / s)))
    have haone : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hazero
    have hp : 1 ≤ (a : ℝ) ^ (1 - 1 / s) := Real.one_le_rpow haone he.le
    exact hsmall.trans ((le_max_left H cost).trans (le_mul_of_one_le_right hB.le hp))
  · right
    have haH : H < (a : ℝ) := lt_of_not_ge hsmall
    have hapos : 0 < (a : ℝ) := hH.trans haH
    let t := ((a : ℝ) / A) ^ (1 / s)
    have hbase : 0 < (a : ℝ) / A := div_pos hapos hA
    have htpos : 0 < t := Real.rpow_pos_of_pos hbase _
    have hroot : t ^ s = (a : ℝ) / A := by
      dsimp [t]
      rw [<- Real.rpow_mul hbase.le]
      have hmul : (1 / s) * s = 1 := div_mul_cancel₀ 1 (ne_of_gt hspos)
      rw [hmul, Real.rpow_one]
    have htwo : (2 : ℝ) ^ s < (a : ℝ) / A := by
      apply (lt_div_iff₀ hA).2
      simpa only [H, mul_comm] using haH
    have ht : 2 < t := by
      have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s) htwo hinv
      rw [<- Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
      have hmul : s * (1 / s) = 1 := mul_one_div_cancel (ne_of_gt hspos)
      simpa only [hmul, Real.rpow_one, t] using hh
    let R : ℕ := ⌊t⌋₊
    have hRfloor : (R : ℝ) ≤ t := Nat.floor_le htpos.le
    have hRlower : t / 2 ≤ (R : ℝ) := by
      have hh : t < (R : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    have hR : 1 ≤ R := Nat.le_floor (n := 1) (by norm_num; linarith)
    have hRpos : 0 < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hR
    have hscale : 3 * D * (2 * (R : ℝ)) ^ s ≤ (a : ℝ) := by
      have hh := Real.rpow_le_rpow (Nat.cast_nonneg R) hRfloor hspos.le
      calc
        3 * D * (2 * (R : ℝ)) ^ s = A * (R : ℝ) ^ s := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg R)]
          dsimp [A]
          ring
        _ ≤ A * t ^ s := mul_le_mul_of_nonneg_left hh hA.le
        _ = (a : ℝ) := by rw [hroot]; exact mul_div_cancel₀ _ (ne_of_gt hA)
    have hrootprod : A ^ (1 / s) * t = (a : ℝ) ^ (1 / s) := by
      dsimp [t]
      rw [Real.div_rpow hapos.le hA.le]
      exact mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hA _))
    have hprod : (a : ℝ) ^ (1 - 1 / s) * (a : ℝ) ^ (1 / s) = (a : ℝ) := by
      rw [<- Real.rpow_add hapos]
      have hh : (1 - 1 / s) + 1 / s = 1 := by ring
      rw [hh, Real.rpow_one]
    have hidentity : (cost * (a : ℝ) ^ (1 - 1 / s)) * (t / 2) = K * (a : ℝ) := by
      calc
        (cost * (a : ℝ) ^ (1 - 1 / s)) * (t / 2) =
            K * ((a : ℝ) ^ (1 - 1 / s) * (A ^ (1 / s) * t)) := by dsimp [cost]; ring
        _ = K * (a : ℝ) := by rw [hrootprod, hprod]
    have hbound : K * (a : ℝ) / (R : ℝ) ≤ cost * (a : ℝ) ^ (1 - 1 / s) := by
      apply (div_le_iff₀ hRpos).2
      rw [<- hidentity]
      exact mul_le_mul_of_nonneg_left hRlower
        (mul_nonneg hcost.le (Real.rpow_nonneg hapos.le _))
    refine ⟨R, hR, hscale, hbound.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right H cost) (Real.rpow_nonneg hapos.le _)

end FractionalDimension