import FractionalDimension.ExternalInputs

namespace FractionalDimension

noncomputable def geometricCoefficient (B c : ℝ) : ℝ := B / (1 - (2 / 3 : ℝ) ^ c)

theorem geometric_ratio_lt_one {c : ℝ} (hc : 0 < c) : (2 / 3 : ℝ) ^ c < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hc

theorem geometricCoefficient_pos {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    0 < geometricCoefficient B c :=
  div_pos hB (sub_pos.mpr (geometric_ratio_lt_one hc))

theorem coefficient_le_geometricCoefficient {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    B ≤ geometricCoefficient B c := by
  unfold geometricCoefficient
  apply (le_div_iff₀ (sub_pos.mpr (geometric_ratio_lt_one hc))).2
  have hq : 0 ≤ (2 / 3 : ℝ) ^ c := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- One separator cost plus the child's geometric budget fits exactly within
its parent's budget, under the two-thirds cardinal contraction. -/
theorem separator_child_budget {B c u v : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hcontract : 3 * v ≤ 2 * u) :
    B * u ^ c + geometricCoefficient B c * v ^ c ≤ geometricCoefficient B c * u ^ c := by
  have hK : 0 < geometricCoefficient B c := geometricCoefficient_pos hB hc
  have hvbound : v ≤ (2 / 3 : ℝ) * u := by linarith
  have hpow : v ^ c ≤ (2 / 3 : ℝ) ^ c * u ^ c := by
    have h := Real.rpow_le_rpow hv hvbound hc.le
    simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hu] using h
  have hden : 1 - (2 / 3 : ℝ) ^ c ≠ 0 := ne_of_gt (sub_pos.mpr (geometric_ratio_lt_one hc))
  have hidentity : geometricCoefficient B c * (1 - (2 / 3 : ℝ) ^ c) = B := by
    exact div_mul_cancel₀ B hden
  calc
    B * u ^ c + geometricCoefficient B c * v ^ c ≤
        B * u ^ c + geometricCoefficient B c * ((2 / 3 : ℝ) ^ c * u ^ c) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hpow hK.le) _
    _ = (B + geometricCoefficient B c * (2 / 3 : ℝ) ^ c) * u ^ c := by ring
    _ = geometricCoefficient B c * u ^ c := by
      have hcoeff : B + geometricCoefficient B c * (2 / 3 : ℝ) ^ c = geometricCoefficient B c := by
        nlinarith only [hidentity]
      rw [hcoeff]

end FractionalDimension