import GraphInterpolation.CompactTransporters
import InitialGap.IntegralOrbitHeight

namespace GraphInterpolation
open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups
noncomputable section

/-- A nonparabolic integral matrix inverts cusp height, uniformly in horizontal position. -/
theorem nonparabolic_height_le (g : IntegralGroup) (hc : g 1 0 ≠ 0) (z : ℍ) :
    (g • z).im ≤ 1 / z.im := by
  have hcI : (1 : ℤ) ≤ (g 1 0)^2 := by
    have h := sq_pos_of_ne_zero hc
    omega
  have hcR : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by exact_mod_cast hcI
  have hden : z.im^2 ≤ ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 +
      ((g 1 0 : ℝ)*z.im)^2 := by
    have h := mul_le_mul_of_nonneg_right hcR (sq_nonneg z.im)
    nlinarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))]
  calc
    (g • z).im = z.im / (((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2+
      ((g 1 0 : ℝ)*z.im)^2) := InitialGap.actual_im g z
    _ ≤ z.im/z.im^2 := div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hden
    _ = 1/z.im := by field_simp

/-- Above height one, every actual return is parabolic (including the center). -/
theorem high_cusp_return (g : IntegralGroup) (z : ℍ)
    (hz : 1 < z.im) (hgz : 1 < (g • z).im) : g 1 0 = 0 := by
  by_contra hc
  have h := nonparabolic_height_le g hc z
  have hi : 1/z.im < 1 := (div_lt_one z.im_pos).mpr hz
  linarith

/-- Two high lifts of the same point differ by an actual parabolic matrix. -/
theorem high_lifts_relative_parabolic (g h : IntegralGroup) (z : ℍ)
    (hg : 1 < (g • z).im) (hh : 1 < (h • z).im) : (h*g⁻¹) 1 0 = 0 := by
  apply high_cusp_return (h*g⁻¹) (g • z) hg
  simpa only [mul_smul, inv_smul_smul] using hh

/-- Hence high lifts have exactly equal heights, not just comparable heights. -/
theorem high_lifts_height_eq (g h : IntegralGroup) (z : ℍ)
    (hg : 1 < (g • z).im) (hh : 1 < (h • z).im) : (h • z).im = (g • z).im := by
  have he := InitialGap.IntegralOrbitHeight20261016.im_eq_of_lowerLeft_zero
    (h*g⁻¹) (high_lifts_relative_parabolic g h z hg hh) (g • z)
  simpa only [mul_smul, inv_smul_smul] using he

end
end GraphInterpolation
