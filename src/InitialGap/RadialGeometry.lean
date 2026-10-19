import InitialGap.RadialRows

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

lemma complex_dist_sq (z w : ℍ) :
    dist (z : ℂ) w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  simp only [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, coe_re, coe_im]
  ring

/-- Exact Euclidean disk equation for the actual radial parameter region. -/
theorem cutoff_disk_iff (R : ℝ) (z w : ℍ) :
    pointPair z w ≤ R ↔
      (w.re-z.re)^2 + (w.im-(1+2*R)*z.im)^2 ≤ 4*R*(R+1)*z.im^2 := by
  rw [pointPair, div_le_iff₀ (by positivity), complex_dist_sq]
  constructor <;> intro h <;> nlinarith

/-- Explicit positive lower height bound, without square roots. -/
theorem cutoff_height_bounds {R : ℝ} (hR : 0 ≤ R) (z w : ℍ)
    (h : pointPair z w ≤ R) :
    z.im / (2+4*R) ≤ w.im ∧ w.im ≤ (2+4*R)*z.im := by
  have hp : 0 < 2+4*R := by positivity
  have he := (div_le_iff₀ (show 0 < 4*z.im*w.im by positivity)).mp h
  rw [complex_dist_sq] at he
  have hs : (z.im-w.im)^2 ≤ 4*R*z.im*w.im := by nlinarith [sq_nonneg (z.re-w.re)]
  constructor
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg w.im, z.im_pos]
  · nlinarith [sq_nonneg z.im, w.im_pos]

/-- The actual support lies in a finite rectangle separated from the real axis. -/
theorem cutoff_rectangle {R : ℝ} (hR : 0 ≤ R) (z w : ℍ)
    (h : pointPair z w ≤ R) :
    |w.re-z.re| ≤ (2+4*R)*z.im ∧
      z.im/(2+4*R) ≤ w.im ∧ w.im ≤ (2+4*R)*z.im := by
  have hb := cutoff_height_bounds hR z w h
  have hd := (cutoff_disk_iff R z w).mp h
  have hs : (w.re-z.re)^2 ≤ ((2+4*R)*z.im)^2 := by
    nlinarith [sq_nonneg (w.im-(1+2*R)*z.im), sq_nonneg z.im]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa using hs), hb⟩

/-- The matrix sum-of-squares identity is derived from the actual action at i. -/
theorem cosh_integral_I (g : IntegralGroup) :
    Real.cosh (dist I (g • I)) =
      ((g 0 0 : ℝ)^2+(g 0 1 : ℝ)^2+(g 1 0 : ℝ)^2+(g 1 1 : ℝ)^2)/2 := by
  rw [UpperHalfPlane.cosh_dist, complex_dist_sq, actual_re, actual_im]
  simp only [I_re, I_im, horizontalImage, transformedHeight, denominatorSq,
    mul_zero, zero_add, mul_one]
  have hd := actual_denominator_pos g I
  simp only [denominatorSq, I_re, I_im, mul_zero, zero_add, mul_one] at hd
  have hdet := integral_det g
  field_simp
  nlinarith [sq_nonneg ((g 0 0 : ℝ)*(g 1 1 : ℝ)-(g 0 1 : ℝ)*(g 1 0 : ℝ)-1)]

end
end InitialGap.RadialRows20261016
