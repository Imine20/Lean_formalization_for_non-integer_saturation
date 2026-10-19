import InitialGap.AngularBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real

/-- The radial tangent is obtained from the actual coordinate derivatives. -/
theorem polarAmbient_hasDerivAt_radius (t θ : ℝ) :
    HasDerivAt (fun r => polarAmbient (r, θ))
      (sin θ / polarDenom t θ ^ 2,
       (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2) t :=
  (polarX_hasDerivAt_radius t θ).prodMk (polarY_hasDerivAt_radius t θ)

theorem polarAmbient_hasDerivAt_angle (t θ : ℝ) :
    HasDerivAt (fun a => polarAmbient (t, a))
      (sinh t * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2,
       -sinh t * sin θ / polarDenom t θ ^ 2) θ :=
  (polarX_hasDerivAt_angle t θ).prodMk (polarY_hasDerivAt_angle t θ)

theorem upperCoordinateDomain_isOpen : IsOpen upperCoordinateDomain :=
  isOpen_lt continuous_const continuous_snd

/-- Chain rule for every naturally smooth ambient function, with no PDE certificate. -/
theorem angularProfile_hasDerivAt_radius {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t θ : ℝ) :
    HasDerivAt (fun r => angularProfile f r θ)
      (fderiv ℝ f (polarAmbient (t, θ))
        (sin θ / polarDenom t θ ^ 2,
         (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2)) t := by
  have hd := (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds
    (polarAmbient_mem_domain (t, θ)))).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt t (polarAmbient_hasDerivAt_radius t θ)

theorem angularProfile_hasDerivAt_angle {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t θ : ℝ) :
    HasDerivAt (angularProfile f t)
      (fderiv ℝ f (polarAmbient (t, θ))
        (sinh t * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2,
         -sinh t * sin θ / polarDenom t θ ^ 2)) θ := by
  have hd := (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds
    (polarAmbient_mem_domain (t, θ)))).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt θ (polarAmbient_hasDerivAt_angle t θ)

/-- At the center the radial tangent is the ordinary unit circle tangent. -/
theorem angularProfile_hasDerivAt_center {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (θ : ℝ) :
    HasDerivAt (fun r => angularProfile f r θ)
      (fderiv ℝ f (0, 1) (sin θ, cos θ)) 0 := by
  simpa [polarAmbient, polarX, polarY, polarDenom] using
    angularProfile_hasDerivAt_radius hf 0 θ

end InitialGap.SphericalMultiplier20261016
