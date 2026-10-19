import InitialGap.AmbientHessian
import InitialGap.PolarMetric

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real

theorem profile_radial_second {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t θ : ℝ) :
    deriv (fun r => deriv (fun q => angularProfile f q θ) r) t =
      fderiv ℝ (fderiv ℝ f) (polarAmbient (t, θ))
        (polarRadialVelocity t θ) (polarRadialVelocity t θ) +
      fderiv ℝ f (polarAmbient (t, θ)) (polarRadialAcceleration t θ) := by
  have he : (fun r => deriv (fun q => angularProfile f q θ) r) =
      fun r => fderiv ℝ f (polarAmbient (r, θ)) (polarRadialVelocity r θ) := by
    funext r
    exact (angularProfile_hasDerivAt_radius hf r θ).deriv
  rw [he]
  exact (curveHessian_hasDerivAt hf (p := fun r => polarAmbient (r, θ))
    (v := fun r => polarRadialVelocity r θ) (t := t)
    (polarAmbient_mem_domain (t, θ))
    (polarAmbient_hasDerivAt_radius t θ) (polarRadialVelocity_hasDerivAt t θ)).deriv

theorem profile_angular_second {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t θ : ℝ) :
    deriv (deriv (angularProfile f t)) θ =
      fderiv ℝ (fderiv ℝ f) (polarAmbient (t, θ))
        (polarAngularVelocity t θ) (polarAngularVelocity t θ) +
      fderiv ℝ f (polarAmbient (t, θ)) (polarAngularAcceleration t θ) := by
  have he : deriv (angularProfile f t) =
      fun a => fderiv ℝ f (polarAmbient (t, a)) (polarAngularVelocity t a) := by
    funext a
    exact (angularProfile_hasDerivAt_angle hf t a).deriv
  rw [he]
  exact (curveHessian_hasDerivAt hf (p := fun a => polarAmbient (t, a))
    (v := polarAngularVelocity t) (t := θ)
    (polarAmbient_mem_domain (t, θ))
    (polarAmbient_hasDerivAt_angle t θ) (polarAngularVelocity_hasDerivAt t θ)).deriv

theorem bilinear_pair_eval (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (v w : ℝ × ℝ) :
    H v w = v.1 * w.1 * H (1, 0) (1, 0) + v.1 * w.2 * H (1, 0) (0, 1) +
      v.2 * w.1 * H (0, 1) (1, 0) + v.2 * w.2 * H (0, 1) (0, 1) := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem polar_hessian_trace (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    H (polarRadialVelocity t θ) (polarRadialVelocity t θ) +
      (sinh t ^ 2)⁻¹ * H (polarAngularVelocity t θ) (polarAngularVelocity t θ) =
      polarY t θ ^ 2 * (H (1, 0) (1, 0) + H (0, 1) (0, 1)) := by
  have hd := (polarDenom_pos t θ).ne'
  have hs : sinh t ≠ 0 := sinh_ne_zero.mpr ht
  have hm := polar_metric_identity t θ
  rw [bilinear_pair_eval H (polarRadialVelocity t θ) (polarRadialVelocity t θ),
    bilinear_pair_eval H (polarAngularVelocity t θ) (polarAngularVelocity t θ)]
  dsimp [polarRadialVelocity, polarAngularVelocity, polarY]
  field_simp [hd, hs]
  nlinarith [congrArg (fun a : ℝ => H (1, 0) (1, 0) * a) hm,
    congrArg (fun a : ℝ => H (0, 1) (0, 1) * a) hm]

end InitialGap.SphericalMultiplier20261016
