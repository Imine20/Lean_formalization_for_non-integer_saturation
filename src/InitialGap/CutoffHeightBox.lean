import InitialGap.RadialGeometry

/-! A genuine scaled Euclidean box INSIDE the actual hyperbolic seed cutoff.
This is a geometric input to a scalar integral lower bound, not that integral
estimate itself, nor a spectral or uniform-gap assertion. -/
open UpperHalfPlane MeasureTheory
namespace InitialGap.CutoffHeightBox20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
noncomputable section
open scoped Classical

/-- The constants are uniform in the actual center and radius R>=1. -/
theorem pointPair_le_of_scaled_height_box {R : Real} (hR : 1 <= R) (z w : UpperHalfPlane)
    (hx : |w.re-z.re| <= R*z.im)
    (hlo : R*z.im <= w.im) (hhi : w.im <= 2*R*z.im) :
    pointPair z w <= R := by
  have hR0 : 0 <= R := by linarith
  have hx0 : 0 <= R*z.im-(w.re-z.re) := sub_nonneg.mpr (abs_le.mp hx).2
  have hx1 : 0 <= R*z.im+(w.re-z.re) := by linarith [(abs_le.mp hx).1]
  have hy0 : 0 <= w.im-R*z.im := sub_nonneg.mpr hlo
  have hy1 : 0 <= 2*R*z.im-w.im := sub_nonneg.mpr hhi
  have hzR : z.im <= R*z.im := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) z.im_pos.le]
  have hzy : 0 <= z.im*(w.im-z.im) :=
    mul_nonneg z.im_pos.le (sub_nonneg.mpr (hzR.trans hlo))
  have hRy : 0 <= R*z.im*w.im := by positivity
  rw [pointPair, div_le_iff₀ (by positivity), complex_dist_sq]
  nlinarith [mul_nonneg hx0 hx1, mul_nonneg hy0 hy1, sq_nonneg z.im]

/-- In particular the unscaled rectangle [-R,R] by [R,2R] lies in the seed at i. -/
theorem pointPair_I_le_of_height_box {R : Real} (hR : 1 <= R) (w : UpperHalfPlane)
    (hx : |w.re| <= R) (hlo : R <= w.im) (hhi : w.im <= 2*R) :
    pointPair I w <= R := by
  apply pointPair_le_of_scaled_height_box hR I w
  · simpa using hx
  · simpa using hlo
  · simpa using hhi

/-- The ACTUAL extended nonnegative seed is identically one on the proved box. -/
theorem cutoffSeed_eq_one_of_scaled_height_box {R : Real} (hR : 1 <= R) (z w : UpperHalfPlane)
    (hx : |w.re-z.re| <= R*z.im)
    (hlo : R*z.im <= w.im) (hhi : w.im <= 2*R*z.im) :
    cutoffSeed R z w = 1 := by
  simp only [cutoffSeed, radialSeed, if_pos (pointPair_le_of_scaled_height_box hR z w hx hlo hhi)]

end
end InitialGap.CutoffHeightBox20261016
