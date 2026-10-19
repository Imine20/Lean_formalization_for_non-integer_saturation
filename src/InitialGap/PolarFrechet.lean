import InitialGap.PolarSecond
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Fin

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real

def polarDifferential (t θ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (polarRadialVelocity t θ) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (polarAngularVelocity t θ)

theorem polarAmbient_fderiv_radius (t θ : ℝ) :
    fderiv ℝ polarAmbient (t, θ) (1, 0) = polarRadialVelocity t θ := by
  have h := (polarAmbient_smooth.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
  exact h.unique (polarAmbient_hasDerivAt_radius t θ)

theorem polarAmbient_fderiv_angle (t θ : ℝ) :
    fderiv ℝ polarAmbient (t, θ) (0, 1) = polarAngularVelocity t θ := by
  have h := (polarAmbient_smooth.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  exact h.unique (polarAmbient_hasDerivAt_angle t θ)

theorem polarAmbient_fderiv (t θ : ℝ) :
    fderiv ℝ polarAmbient (t, θ) = polarDifferential t θ := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, polarAmbient_fderiv_radius, polarAmbient_fderiv_angle]
  rfl

theorem polarAmbient_hasFDerivAt (t θ : ℝ) :
    HasFDerivAt polarAmbient (polarDifferential t θ) (t, θ) := by
  rw [← polarAmbient_fderiv]
  exact (polarAmbient_smooth.differentiable (by simp) (t, θ)).hasFDerivAt

/-- Actual determinant of the coordinate matrix of the ambient derivative. -/
theorem polarAmbient_coordinate_det (t θ : ℝ) :
    (fderiv ℝ polarAmbient (t, θ) (1, 0)).1 *
        (fderiv ℝ polarAmbient (t, θ) (0, 1)).2 -
      (fderiv ℝ polarAmbient (t, θ) (0, 1)).1 *
        (fderiv ℝ polarAmbient (t, θ) (1, 0)).2 =
      -sinh t / polarDenom t θ ^ 2 := by
  rw [polarAmbient_fderiv_radius, polarAmbient_fderiv_angle]
  exact polarJacobian_eq t θ

/-- The genuine ambient Frechet determinant, with no Jacobian assumption. -/
theorem polarAmbient_det (t θ : ℝ) :
    (fderiv ℝ polarAmbient (t, θ)).toLinearMap.det =
      -sinh t / polarDenom t θ ^ 2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr] using
    polarAmbient_coordinate_det t θ

end InitialGap.SphericalMultiplier20261016
