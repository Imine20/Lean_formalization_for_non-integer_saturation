import GraphInterpolation.ConcreteBumpSeedV1
import GraphInterpolation.Periodization
import Mathlib.NumberTheory.Modular
import Mathlib.Data.Real.Sqrt

/-!
# Exact seed values on the truncated standard fundamental domain

SOURCE_NOT_COMPILED: complete proof-source preparation only. The seed is the
actual three-bump product; its value, support, smoothness and compactness are
not assumptions here. Positivity below is an intermediate statement on the
actual orbit saturation of the truncated core. Coverage of the support of a
future invariant cutoff, and global smoothness of its product with the
normalized candidate, remain separate obligations.
-/

namespace GraphInterpolation.ConcreteBumpCoreV1

open UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1
open scoped MatrixGroups

/-- The exact coordinate bounds needed by the three actual bump factors. -/
theorem rhoY_eq_one_of_coordinates (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hx : abs z.re ≤ (1 / 2 : ℝ)) (hl : (5 / 6 : ℝ) ≤ z.im)
    (hu : z.im ≤ 2 * Y) : rhoY Y z = 1 := by
  have hYpos : 0 < Y := by linarith
  have hbx : bx z.re = 1 := by
    apply bx.one_of_mem_closedBall
    change dist z.re 0 ≤ (1 / 2 : ℝ)
    simpa only [Real.dist_eq, sub_zero] using hx
  have hbl : bl z.im = 0 := by
    apply bl.zero_of_le_dist
    change (5 / 6 : ℝ) ≤ dist z.im 0
    simpa only [Real.dist_eq, sub_zero, abs_of_pos z.im_pos] using hl
  have hbu : bu (z.im / Y) = 1 := by
    apply bu.one_of_mem_closedBall
    change dist (z.im / Y) 0 ≤ (2 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hYpos.le)]
    exact (div_le_iff₀ hYpos).mpr hu
  simp only [rhoY, hbx, hbl, hbu, sub_zero, one_mul]

/-- Mathlib's actual closed standard domain gives the familiar positive height bound. -/
theorem fd_im_ge_sqrt_three_halves (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    Real.sqrt 3 / 2 ≤ z.im := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg z.im_pos.le (by norm_num)
  · nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz]

/-- The lower bump's outer radius lies strictly below the standard domain. -/
theorem five_sixths_lt_sqrt_three_halves : (5 / 6 : ℝ) < Real.sqrt 3 / 2 := by
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ (5 / 6 : ℝ) * 2)).mpr (by norm_num)

/-- No seed-value premise is needed on the actual truncated canonical domain. -/
theorem rhoY_eq_one_on_truncated_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ ModularGroup.fd) (hheight : z.im ≤ 2 * Y) : rhoY Y z = 1 := by
  have hlow : (5 / 6 : ℝ) ≤ z.im :=
    (lt_of_lt_of_le five_sixths_lt_sqrt_three_halves
      (fd_im_ge_sqrt_three_halves z hz)).le
  exact rhoY_eq_one_of_coordinates Y hY z hz.2 hlow hheight

/-- This explicit representative condition is intermediate; no global cutoff coverage is assumed. -/
theorem periodize_pos_of_truncated_fd_representative (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : ∃ g : IntegralGroup, g • z ∈ ModularGroup.fd ∧ (g • z).im ≤ 2 * Y) :
    0 < GraphInterpolation.periodize (rhoY Y) z := by
  refine GraphInterpolation.periodize_pos (rhoY Y) (rhoY_hasCompactSupport Y hY)
    (fun w => (rhoY_mem_Icc Y w).1) z ?_
  rcases hz with ⟨g, hfd, hheight⟩
  refine ⟨g, ?_⟩
  rw [rhoY_eq_one_on_truncated_fd Y hY (g • z) hfd hheight]
  norm_num

end GraphInterpolation.ConcreteBumpCoreV1
