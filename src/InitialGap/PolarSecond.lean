import InitialGap.PolarChain

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real

def polarRadialVelocity (t θ : ℝ) : ℝ × ℝ :=
  (sin θ / polarDenom t θ ^ 2,
   (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2)
def polarAngularVelocity (t θ : ℝ) : ℝ × ℝ :=
  (sinh t * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2,
   -sinh t * sin θ / polarDenom t θ ^ 2)
def polarRadialAcceleration (t θ : ℝ) : ℝ × ℝ :=
  (2 * sin θ * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 3,
   ((sinh t * cos θ - cosh t) * polarDenom t θ +
     2 * (cosh t * cos θ - sinh t)^2) / polarDenom t θ ^ 3)
def polarAngularAcceleration (t θ : ℝ) : ℝ × ℝ :=
  (sinh t * (-cosh t * sin θ * polarDenom t θ -
      2 * (cosh t * cos θ - sinh t) * sinh t * sin θ) / polarDenom t θ ^ 3,
   (-sinh t * cos θ * polarDenom t θ +
      2 * sinh t ^ 2 * sin θ ^ 2) / polarDenom t θ ^ 3)

theorem polarDenom_hasDerivAt_radius (t θ : ℝ) :
    HasDerivAt (fun r => polarDenom r θ) (sinh t - cosh t * cos θ) t :=
  (hasDerivAt_cosh t).sub ((hasDerivAt_sinh t).mul_const (cos θ))
theorem polarDenom_hasDerivAt_angle (t θ : ℝ) :
    HasDerivAt (polarDenom t) (sinh t * sin θ) θ := by
  convert (hasDerivAt_const θ (cosh t)).sub
    ((hasDerivAt_cos θ).const_mul (sinh t)) using 1 <;> first | rfl | ring

theorem polarRadialVelocity_hasDerivAt (t θ : ℝ) :
    HasDerivAt (fun r => polarRadialVelocity r θ) (polarRadialAcceleration t θ) t := by
  have hd := (polarDenom_pos t θ).ne'
  have hD := (polarDenom_hasDerivAt_radius t θ).pow 2
  have hx := (hasDerivAt_const t (sin θ)).div hD (pow_ne_zero 2 hd)
  have hy := (((hasDerivAt_cosh t).mul_const (cos θ)).sub
    (hasDerivAt_sinh t)).div hD (pow_ne_zero 2 hd)
  convert hx.prodMk hy using 1 <;>
    dsimp [polarRadialVelocity, polarRadialAcceleration] <;> field_simp [hd] <;> ring

theorem polarAngularVelocity_hasDerivAt (t θ : ℝ) :
    HasDerivAt (polarAngularVelocity t) (polarAngularAcceleration t θ) θ := by
  have hd := (polarDenom_pos t θ).ne'
  have hD := (polarDenom_hasDerivAt_angle t θ).pow 2
  have hx := ((((hasDerivAt_cos θ).const_mul (cosh t)).sub_const (sinh t)).const_mul
    (sinh t)).div hD (pow_ne_zero 2 hd)
  have hy := ((hasDerivAt_sin θ).const_mul (-sinh t)).div hD (pow_ne_zero 2 hd)
  convert hx.prodMk hy using 1 <;> first
    | rfl
    | (dsimp [polarAngularVelocity, polarAngularAcceleration] <;> field_simp [hd] <;> ring)

end InitialGap.SphericalMultiplier20261016
