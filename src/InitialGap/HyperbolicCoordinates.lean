import InitialGap.HeightRigidity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace InitialGap
/-- Squared denominator of a real determinant-one fractional linear map. -/
def denominatorSq (c d x y : ℝ) : ℝ := (c*x+d)^2 + (c*y)^2

def horizontalImage (a b c d x y : ℝ) : ℝ :=
  ((a*x+b)*(c*x+d) + a*c*y^2) / denominatorSq c d x y

theorem denominatorSq_pos {c d x y : ℝ} (hy : 0 < y)
    (hcd : c ≠ 0 ∨ d ≠ 0) : 0 < denominatorSq c d x y := by
  dsimp [denominatorSq]
  rcases hcd with hc | hd
  · have : 0 < (c*y)^2 := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
    positivity
  · by_cases hc : c = 0
    · simp [hc, sq_pos_of_ne_zero hd]
    · have : 0 < (c*y)^2 := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
      positivity

/-- Entries of the differential: the Cauchy-Riemann pattern is explicit. -/
def tangentA (c d x y : ℝ) : ℝ :=
  ((c*x+d)^2 - (c*y)^2) / (denominatorSq c d x y)^2
def tangentB (c d x y : ℝ) : ℝ :=
  (2*(c*x+d)*(c*y)) / (denominatorSq c d x y)^2

theorem tangent_norm {c d x y : ℝ} (h : denominatorSq c d x y ≠ 0) :
    (tangentA c d x y)^2 + (tangentB c d x y)^2 =
      1 / (denominatorSq c d x y)^2 := by
  dsimp [tangentA, tangentB]
  field_simp
  dsimp [denominatorSq]
  ring

/-- Jacobian times transformed hyperbolic density equals original density.
This is a local density identity, not yet a quotient change-of-variables theorem. -/
theorem hyperbolic_density_identity {c d x y : ℝ} (hy : y ≠ 0)
    (h : denominatorSq c d x y ≠ 0) :
    (1 / (transformedHeight c d x y)^2) *
      ((tangentA c d x y)^2 + (tangentB c d x y)^2) = 1/y^2 := by
  rw [tangent_norm h]
  change (1 / (y / denominatorSq c d x y)^2) * _ = _
  field_simp

/-- The same local differential preserves the scalar Dirichlet integrand after
Jacobian cancellation. It applies to arbitrary two real gradient components. -/
theorem dirichlet_density_identity {c d x y : ℝ}
    (h : denominatorSq c d x y ≠ 0) (p q : ℝ) :
    (tangentA c d x y*p - tangentB c d x y*q)^2 +
      (tangentB c d x y*p + tangentA c d x y*q)^2 =
      (p^2+q^2) / (denominatorSq c d x y)^2 := by
  calc
    _ = ((tangentA c d x y)^2 + (tangentB c d x y)^2)*(p^2+q^2) := by ring
    _ = _ := by rw [tangent_norm h]; ring

/-- Vertical derivatives of the true height coordinate. -/
theorem height_deriv_y {c d x y : ℝ} (h : denominatorSq c d x y ≠ 0) :
    HasDerivAt (fun t => transformedHeight c d x t) (tangentA c d x y) y := by
  have hd := ((hasDerivAt_const y ((c*x+d)^2)).add
    (((hasDerivAt_id y).const_mul c).pow 2))
  convert (hasDerivAt_id y).div hd h using 1 <;>
    first
    | rfl
    | (simp only [tangentA, denominatorSq, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, id_eq]
       congr 1
       ring)

/-- Horizontal derivative of height, including its sign. -/
theorem height_deriv_x {c d x y : ℝ} (h : denominatorSq c d x y ≠ 0) :
    HasDerivAt (fun t => transformedHeight c d t y) (-tangentB c d x y) x := by
  have hd := ((((hasDerivAt_id x).const_mul c).add_const d).pow 2).add_const ((c*y)^2)
  convert (hasDerivAt_const x y).div hd h using 1 <;>
    first
    | rfl
    | (simp only [tangentB, denominatorSq, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, id_eq]
       ring)
/-- Horizontal derivatives complete the actual conformal Jacobian, using det=1. -/
theorem horizontal_deriv_x {a b c d x y : ℝ} (had : a*d-b*c=1)
    (h : denominatorSq c d x y ≠ 0) :
    HasDerivAt (fun t => horizontalImage a b c d t y) (tangentA c d x y) x := by
  have hn := ((((hasDerivAt_id x).const_mul a).add_const b).mul
    (((hasDerivAt_id x).const_mul c).add_const d)).add_const (a*c*y^2)
  have hd := ((((hasDerivAt_id x).const_mul c).add_const d).pow 2).add_const ((c*y)^2)
  convert hn.div hd h using 1 <;>
    first
    | rfl
    | (simp only [tangentA, denominatorSq, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, id_eq]
       congr 1
       linear_combination -((c*x+d)^2 - (c*y)^2) * had)

theorem horizontal_deriv_y {a b c d x y : ℝ} (had : a*d-b*c=1)
    (h : denominatorSq c d x y ≠ 0) :
    HasDerivAt (fun t => horizontalImage a b c d x t) (tangentB c d x y) y := by
  have hn := (((hasDerivAt_id y).pow 2).const_mul (a*c)).const_add ((a*x+b)*(c*x+d))
  have hd := (((hasDerivAt_id y).const_mul c).pow 2).const_add ((c*x+d)^2)
  convert hn.div hd h using 1 <;>
    first
    | rfl
    | (simp only [tangentB, denominatorSq, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, id_eq]
       congr 1
       linear_combination -(2*c*y*(c*x+d))*had)
end InitialGap
