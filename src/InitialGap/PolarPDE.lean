import InitialGap.PolarHessian

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane

/-- The transformed Laplacian is derived from the actual Hessian chain rule
and the metric coefficients of the actual polar chart. -/
theorem polar_laplacian_identity {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    deriv (fun r => deriv (fun q => angularProfile f q θ) r) t +
      (cosh t / sinh t) * deriv (fun r => angularProfile f r θ) t +
      (sinh t ^ 2)⁻¹ * deriv (deriv (angularProfile f t)) θ =
      polarY t θ ^ 2 * (partialXX f (polarAmbient (t, θ)) +
        partialYY f (polarAmbient (t, θ))) := by
  rw [profile_radial_second hf, profile_angular_second hf,
    (angularProfile_hasDerivAt_radius hf t θ).deriv,
    partialXX_eq_hessian hf (polarAmbient_mem_domain (t, θ)),
    partialYY_eq_hessian hf (polarAmbient_mem_domain (t, θ))]
  have htrace := polar_hessian_trace (fderiv ℝ (fderiv ℝ f) (polarAmbient (t, θ))) ht θ
  have hlin := congrArg (fderiv ℝ f (polarAmbient (t, θ))) (polar_acceleration_cancel ht θ)
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hlin
  change _ + (cosh t / sinh t) *
    fderiv ℝ f (polarAmbient (t, θ)) (polarRadialVelocity t θ) + _ = _
  nlinarith [htrace, hlin]

/-- Every naturally smooth actual ambient eigenfunction satisfies the
polar PDE; no transformed-PDE or mean-ODE hypothesis is used. -/
theorem eigenfunction_polar_PDE {f : ℝ × ℝ → ℝ} {lam : ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ z : ℍ, hyperbolicLaplacian f z = lam * f (z.re, z.im))
    {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    deriv (fun r => deriv (fun q => angularProfile f q θ) r) t +
      (cosh t / sinh t) * deriv (fun r => angularProfile f r θ) t +
      (sinh t ^ 2)⁻¹ * deriv (deriv (angularProfile f t)) θ =
      -lam * angularProfile f t θ := by
  rw [polar_laplacian_identity hf ht θ]
  have h := hPDE (polarPoint t θ)
  change -(polarY t θ ^ 2) *
    (partialXX f (polarAmbient (t, θ)) + partialYY f (polarAmbient (t, θ))) =
      lam * angularProfile f t θ at h
  linarith

end InitialGap.SphericalMultiplier20261016
