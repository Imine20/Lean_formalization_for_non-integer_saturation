import InitialGap.CompactParameter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open MeasureTheory Real

/-- The genuine mean velocity is an actual compact angular integral. -/
def angularVelocity (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π, parameterVelocity (f ∘ polarAmbient) (t, θ)) / (2 * π)

theorem angularMean_hasDerivAt {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t : ℝ) :
    HasDerivAt (angularMean f) (angularVelocity f t) t := by
  have h := (compactParameter_hasDerivAt (polarPullback_smooth hf) t 0 (2 * π)).div_const (2 * π)
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  convert h using 1 <;>
    first
    | rfl
    | (funext x
       simp only [angularMean, angularVelocity, integral_Icc_eq_integral_Ioc,
         ← intervalIntegral.integral_of_le hle, Function.comp_apply,
         angularProfile])
    | simp only [angularMean, angularVelocity, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle, Function.comp_apply,
        angularProfile]

/-- Pointwise center velocity comes from the genuine ambient differential. -/
theorem parameterVelocity_center {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (θ : ℝ) :
    parameterVelocity (f ∘ polarAmbient) (0, θ) =
      fderiv ℝ f (0, 1) (sin θ, cos θ) := by
  exact (parameter_hasDerivAt (polarPullback_smooth hf) 0 θ).unique
    (angularProfile_hasDerivAt_center hf θ)

/-- The actual angular average has zero initial velocity. -/
theorem angularVelocity_zero {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) : angularVelocity f 0 = 0 := by
  let L := fderiv ℝ f (0, 1)
  have he (θ : ℝ) : parameterVelocity (f ∘ polarAmbient) (0, θ) =
      sin θ * L (1, 0) + cos θ * L (0, 1) := by
    rw [parameterVelocity_center hf]
    have hp : (sin θ, cos θ) = sin θ • ((1, 0) : ℝ × ℝ) +
        cos θ • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    rfl
  unfold angularVelocity
  simp_rw [he]
  have hs : Continuous (fun θ : ℝ => sin θ * L (1, 0)) := by fun_prop
  have hc : Continuous (fun θ : ℝ => cos θ * L (0, 1)) := by fun_prop
  rw [intervalIntegral.integral_add
    (f := fun θ : ℝ => sin θ * L (1, 0))
    (g := fun θ : ℝ => cos θ * L (0, 1))
    (hs.intervalIntegrable 0 (2 * π)) (hc.intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp [integral_sin, integral_cos]

def angularAcceleration (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π,
    parameterVelocity (parameterVelocity (f ∘ polarAmbient)) (t, θ)) / (2 * π)

theorem angularVelocity_hasDerivAt {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (t : ℝ) :
    HasDerivAt (angularVelocity f) (angularAcceleration f t) t := by
  have h := (compactParameter_hasDerivAt
    (parameterVelocity_smooth (polarPullback_smooth hf)) t 0 (2 * π)).div_const (2 * π)
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  convert h using 1 <;>
    first
    | rfl
    | (funext x
       simp only [angularVelocity, angularAcceleration, integral_Icc_eq_integral_Ioc,
         ← intervalIntegral.integral_of_le hle])
    | simp only [angularVelocity, angularAcceleration, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle]

end InitialGap.SphericalMultiplier20261016
