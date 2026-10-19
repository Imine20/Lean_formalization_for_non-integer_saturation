import InitialGap.PolarSecond
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real

/-- The polar acceleration and radial drift cancel in actual ambient coordinates. -/
theorem polar_acceleration_cancel {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    polarRadialAcceleration t θ + (cosh t / sinh t) • polarRadialVelocity t θ +
      (sinh t ^ 2)⁻¹ • polarAngularAcceleration t θ = 0 := by
  have hd := (polarDenom_pos t θ).ne'
  have hs : sinh t ≠ 0 := sinh_ne_zero.mpr ht
  have hm := polar_metric_identity t θ
  have hh := cosh_sq_sub_sinh_sq t
  ext
  · dsimp [polarRadialAcceleration, polarRadialVelocity, polarAngularAcceleration]
    field_simp [hd, hs]
    ring
  · dsimp [polarRadialAcceleration, polarRadialVelocity, polarAngularAcceleration]
    field_simp [hd, hs]
    dsimp [polarDenom] at *
    nlinarith [congrArg (fun a : ℝ => 2 * sinh t * a) hm,
      congrArg (fun a : ℝ => (cosh t - sinh t * cos θ) * cos θ * a) hh]

/-- Orthogonality and the conformal metric coefficient come from actual derivatives. -/
theorem polar_radial_norm_sq (t θ : ℝ) :
    (polarRadialVelocity t θ).1 ^ 2 + (polarRadialVelocity t θ).2 ^ 2 =
      polarY t θ ^ 2 := by
  have hd := (polarDenom_pos t θ).ne'
  have hm := polar_metric_identity t θ
  dsimp [polarRadialVelocity, polarY]
  field_simp [hd]
  nlinarith

theorem polar_mixed_metric (t θ : ℝ) :
    (polarRadialVelocity t θ).1 * (polarAngularVelocity t θ).1 +
      (polarRadialVelocity t θ).2 * (polarAngularVelocity t θ).2 = 0 := by
  dsimp [polarRadialVelocity, polarAngularVelocity]
  ring

end InitialGap.SphericalMultiplier20261016
