import InitialGap.Automorphy
import InitialGap.HyperbolicCoordinates

open scoped MatrixGroups
open UpperHalfPlane
namespace InitialGap

theorem integral_det (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (g 0 0 : ℝ)*(g 1 1 : ℝ) - (g 0 1 : ℝ)*(g 1 0 : ℝ) = 1 := by
  have h := g.property
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem actual_re (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g • z).re = horizontalImage (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im := by
  change (((g • z : ℍ) : ℂ)).re = _
  rw [coe_specialLinearGroup_apply, Complex.div_re]
  simp [horizontalImage, denominatorSq, Complex.normSq_apply]
  congr 1 <;> ring

theorem actual_im (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g • z).im = transformedHeight (g 1 0) (g 1 1) z.re z.im := by
  change (((g • z : ℍ) : ℂ)).im = _
  rw [coe_specialLinearGroup_apply, Complex.div_im]
  simp [transformedHeight, Complex.normSq_apply]
  rw [← sub_div]
  congr 1
  · linear_combination z.im * integral_det g
  · ring

theorem actual_denominator_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    0 < denominatorSq (g 1 0) (g 1 1) z.re z.im := by
  apply denominatorSq_pos z.im_pos
  have hd := integral_det g
  by_cases h : (g 1 0 : ℝ) = 0
  · right; intro hh; rw [h, hh] at hd; norm_num at hd
  · exact Or.inl h

/-- The actual integral action has exactly the local hyperbolic area Jacobian. -/
theorem actual_density (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (1/(g • z).im^2) *
      ((tangentA (g 1 0) (g 1 1) z.re z.im)^2 +
       (tangentB (g 1 0) (g 1 1) z.re z.im)^2) = 1/z.im^2 := by
  rw [actual_im]
  exact hyperbolic_density_identity z.im_pos.ne' (actual_denominator_pos g z).ne'
end InitialGap

namespace InitialGap
open UpperHalfPlane
/-- Exact horizontal coordinate of the lower principal unipotent. -/
theorem lower_re (N : ℕ) (z : ℍ) :
    (lower N • z).re = (z.re + (N : ℝ)*(z.re^2+z.im^2)) /
      (((N : ℝ)*z.re+1)^2 + ((N : ℝ)*z.im)^2) := by
  rw [actual_re]
  simp [horizontalImage, denominatorSq, lower]
  congr 1 <;> ring
end InitialGap
