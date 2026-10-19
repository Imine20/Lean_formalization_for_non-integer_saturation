import GraphInterpolation.Periodization
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.Algebra.Monoid

namespace GraphInterpolation
open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups Manifold ContDiff
noncomputable section

/-- The actual integral action is smooth for the real two-dimensional model. -/
theorem smooth_integral_action (g : IntegralGroup) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℍ => g • z) := by
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => g • z) := by
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)
  intro z
  have hh := _root_.contMDiffAt_iff.mp (hc z)
  apply _root_.contMDiffAt_iff.mpr
  exact ⟨hh.1, hh.2.restrict_scalars ℝ⟩

/-- Actual smooth periodization of any smooth compactly supported real seed.
No local finiteness or smooth orbit certificate is assumed. -/
theorem smooth_periodize (rho : ℍ → ℝ)
    (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ rho) (hs : HasCompactSupport rho) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (periodize rho) := by
  apply contMDiff_finsum _ (locallyFinite_orbit_support rho hs)
  intro g
  exact hr.comp (smooth_integral_action g)

/-- Smoothness of normalized weights is asserted only where the denominator is nonzero. -/
theorem smooth_weight_at (rho : ℍ → ℝ)
    (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ rho) (hs : HasCompactSupport rho)
    (g : IntegralGroup) (z : ℍ) (hz : periodize rho z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (weight rho g) z := by
  exact ((hr.comp (smooth_integral_action g)) z).div₀ ((smooth_periodize rho hr hs) z) hz

end
end GraphInterpolation
