import InitialGap.AngularDifferentiation
import InitialGap.PolarPDE

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open MeasureTheory Real UpperHalfPlane

/-- Actual smooth angular means obey the radial ODE obtained from the ambient PDE. -/
theorem eigenfunction_angularMean_ODE {f : ℝ × ℝ → ℝ} {lam : ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ z : ℍ, hyperbolicLaplacian f z = lam * f (z.re, z.im))
    {t : ℝ} (ht : t ≠ 0) :
    angularAcceleration f t + (cosh t / sinh t) * angularVelocity f t =
      -lam * angularMean f t := by
  let F := f ∘ polarAmbient
  have hF := polarPullback_smooth hf
  have hv : Continuous (fun θ => parameterVelocity F (t, θ)) :=
    (parameterVelocity_continuous hF).comp (continuous_const.prodMk continuous_id)
  have ha : Continuous (fun θ => parameterVelocity (parameterVelocity F) (t, θ)) :=
    (parameterVelocity_continuous (parameterVelocity_smooth hF)).comp
      (continuous_const.prodMk continuous_id)
  have hs := angularProfile_smooth hf t
  have hc : Continuous (deriv (deriv (angularProfile f t))) :=
    (contDiff_infty_iff_deriv.mp hs).2.continuous_deriv (by simp)
  have hp (θ : ℝ) : parameterVelocity (parameterVelocity F) (t, θ) +
      (cosh t / sinh t) * parameterVelocity F (t, θ) +
      (sinh t ^ 2)⁻¹ * deriv (deriv (angularProfile f t)) θ =
      -lam * angularProfile f t θ := by
    have h := eigenfunction_polar_PDE hf hPDE ht θ
    rw [show deriv (fun r => deriv (fun q => angularProfile f q θ) r) t =
      parameterVelocity (parameterVelocity F) (t, θ) from parameter_second_deriv hF t θ,
      show deriv (fun r => angularProfile f r θ) t = parameterVelocity F (t, θ) from
        (parameter_hasDerivAt hF t θ).deriv] at h
    exact h
  have hi := congrArg (fun g : ℝ → ℝ => ∫ θ in (0 : ℝ)..2 * π, g θ) (funext hp)
  rw [intervalIntegral.integral_add
      (f := fun θ : ℝ => parameterVelocity (parameterVelocity F) (t, θ) +
        (cosh t / sinh t) * parameterVelocity F (t, θ))
      (g := fun θ : ℝ => (sinh t ^ 2)⁻¹ * deriv (deriv (angularProfile f t)) θ)
      ((ha.add (continuous_const.mul hv)).intervalIntegrable 0 (2 * π))
      ((continuous_const.mul hc).intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_add
      (f := fun θ : ℝ => parameterVelocity (parameterVelocity F) (t, θ))
      (g := fun θ : ℝ => (cosh t / sinh t) * parameterVelocity F (t, θ))
      (ha.intervalIntegrable 0 (2 * π))
      ((continuous_const.mul hv).intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, angular_second_derivative_integral_zero hf t] at hi
  dsimp [angularAcceleration, angularVelocity, angularMean]
  dsimp only [F] at hi
  linear_combination hi / (2 * π)

end InitialGap.SphericalMultiplier20261016
