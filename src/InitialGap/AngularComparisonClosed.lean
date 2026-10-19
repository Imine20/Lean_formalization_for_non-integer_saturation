import InitialGap.AngularComparison
import InitialGap.RadialEnergyNonnegative

/-! SOURCE-ONLY. Actual smooth ambient PDE solutions are compared using their
DERIVED angular ODE and the new nonnegative-lambda uniqueness lemma. -/
open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane

/-- This uses the original actual angularMean/angularVelocity definitions. -/
theorem actual_angularMean_comparison_nonneg {f h : ℝ × ℝ → ℝ} {lam : ℝ}
    (hlam : 0≤lam)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hh : ContDiffOn ℝ ∞ h upperCoordinateDomain)
    (hfPDE : ∀ z : ℍ, hyperbolicLaplacian f z=lam*f (z.re,z.im))
    (hhPDE : ∀ z : ℍ, hyperbolicLaplacian h z=lam*h (z.re,z.im))
    (hh0 : h (0,1)=1) {t : ℝ} (ht : 0≤t) :
    angularMean f t=f (0,1)*angularMean h t := by
  let m := fun r => angularMean f r-f (0,1)*angularMean h r
  let v := fun r => angularVelocity f r-f (0,1)*angularVelocity h r
  let a := fun r => cosh r/sinh r
  have hm : ∀ r, 0<r → HasDerivAt m (v r) r := by
    intro r _
    exact (angularMean_hasDerivAt hf r).sub ((angularMean_hasDerivAt hh r).const_mul _)
  have hv : ∀ r, 0<r → HasDerivAt v (-a r*v r-lam*m r) r := by
    intro r hr
    have hfr := eigenfunction_angularMean_ODE hf hfPDE hr.ne'
    have hhr := eigenfunction_angularMean_ODE hh hhPDE hr.ne'
    convert (angularVelocity_hasDerivAt hf r).sub
      ((angularVelocity_hasDerivAt hh r).const_mul (f (0,1))) using 1
    dsimp [a,m,v]
    nlinarith [congrArg (fun x : ℝ => f (0,1)*x) hhr]
  have ha : ∀ r, 0<r → 0≤a r := by
    intro r hr
    exact div_nonneg (cosh_pos r).le (sinh_pos_iff.mpr hr).le
  have hm0 : m 0=0 := by simp [m,angularMean_zero,hh0]
  have hv0 : v 0=0 := by simp [v,angularVelocity_zero hf,angularVelocity_zero hh]
  have hz := radial_ode_zero_of_initial_zero_nonneg hlam
    ((angularMean_continuous hf).sub (continuous_const.mul (angularMean_continuous hh))).continuousOn
    ((angularVelocity_continuous hf).sub (continuous_const.mul (angularVelocity_continuous hh))).continuousOn
    hm hv ha hm0 hv0 t ht
  exact sub_eq_zero.mp hz.1

end InitialGap.SphericalMultiplier20261016
