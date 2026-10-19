import InitialGap.PolarCoordinates
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory

def upperCoordinateDomain : Set (ℝ × ℝ) := {p | 0 < p.2}
def polarAmbient (p : ℝ × ℝ) : ℝ × ℝ := (polarX p.1 p.2, polarY p.1 p.2)
def angularProfile (f : ℝ × ℝ → ℝ) (t θ : ℝ) : ℝ := f (polarAmbient (t, θ))
def angularMean (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π, angularProfile f t θ) / (2 * π)

theorem polarAmbient_smooth : ContDiff ℝ ∞ polarAmbient :=
  polarX_smooth.prodMk polarY_smooth

theorem polarAmbient_mem_domain (p : ℝ × ℝ) : polarAmbient p ∈ upperCoordinateDomain :=
  one_div_pos.mpr (polarDenom_pos p.1 p.2)

/-- Genuine smoothness on the open upper half-plane suffices for the full
polar pullback, including the center. No extension below height zero is needed. -/
theorem polarPullback_smooth {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) : ContDiff ℝ ∞ (f ∘ polarAmbient) :=
  hf.comp_contDiff polarAmbient_smooth polarAmbient_mem_domain

theorem angularProfile_smooth {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t : ℝ) :
    ContDiff ℝ ∞ (angularProfile f t) := by
  exact (polarPullback_smooth hf).comp (contDiff_const.prodMk contDiff_id)

theorem angularProfile_periodic (f : ℝ × ℝ → ℝ) (t : ℝ) :
    Function.Periodic (angularProfile f t) (2 * π) := by
  intro θ
  have h := polarPoint_periodic t θ
  have hre := congrArg UpperHalfPlane.re h
  have him := congrArg UpperHalfPlane.im h
  change f (polarX t (θ + 2 * π), polarY t (θ + 2 * π)) =
    f (polarX t θ, polarY t θ)
  rw [show polarX t (θ + 2 * π) = polarX t θ from hre,
    show polarY t (θ + 2 * π) = polarY t θ from him]

theorem periodic_deriv {g : ℝ → ℝ} {P : ℝ} (hg : Function.Periodic g P) :
    Function.Periodic (deriv g) P := by
  intro x
  have he : (fun y => g (y + P)) = g := funext hg
  rw [← deriv_comp_add_const, he]

/-- The actual periodic angular second derivative integrates to zero. -/
theorem angular_second_derivative_integral_zero {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t : ℝ) :
    (∫ θ in (0 : ℝ)..2 * π, deriv (deriv (angularProfile f t)) θ) = 0 := by
  have hs := angularProfile_smooth hf t
  have hs' : ContDiff ℝ ∞ (deriv (angularProfile f t)) :=
    (contDiff_infty_iff_deriv.mp hs).2
  have hc : Continuous (deriv (deriv (angularProfile f t))) :=
    hs'.continuous_deriv (by simp)
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hs'.differentiable (by simp) x) (hc.intervalIntegrable _ _)]
  have hp := periodic_deriv (angularProfile_periodic f t) 0
  simpa only [zero_add, sub_eq_zero] using hp

theorem angularMean_zero (f : ℝ × ℝ → ℝ) : angularMean f 0 = f (0, 1) := by
  have hp : angularProfile f 0 = fun _ => f (0, 1) := by
    funext θ
    simp [angularProfile, polarAmbient, polarX, polarY, polarDenom]
  rw [angularMean, hp]
  simp [Real.pi_ne_zero]

end InitialGap.SphericalMultiplier20261016
