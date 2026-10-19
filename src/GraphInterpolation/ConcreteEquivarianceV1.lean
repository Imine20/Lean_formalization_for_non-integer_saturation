import GraphInterpolation.SmoothCandidate

/-!
# Actual inverse-deck equivariance of the original graph interpolation

SOURCE_NOT_COMPILED. These proof terms preserve the original integral group,
modulus, normalized numerator and actual principal quotient. Reindexing is valid
for arbitrary rho; no finite-support, degree, energy or spectral premise is added.
-/
namespace GraphInterpolation.ConcreteEquivarianceV1
open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups
noncomputable section

/-- Inverse deck action corresponds to RIGHT translation of graph coefficients. -/
theorem graphNumerator_inverse_action (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ) :
    graphNumerator n rho f (A⁻¹ • z) =
      graphNumerator n rho (fun x => f (x * originalReduction n A)) z := by
  unfold graphNumerator
  calc
    _ = ∑ᶠ g : IntegralGroup,
        rho ((g * A⁻¹) • z) * f (originalReduction n (g * A⁻¹) * originalReduction n A) := by
      apply finsum_congr
      intro g
      simp [mul_smul, map_mul, mul_assoc]
    _ = _ := finsum_comp_equiv
      (f := fun k : IntegralGroup =>
        rho (k • z) * f (originalReduction n k * originalReduction n A))
      (Equiv.mulRight A⁻¹)

/-- The actual invariant denominator preserves the same right-translation rule. -/
theorem graphLift_inverse_action (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ) :
    graphLift n rho f (A⁻¹ • z) =
      graphLift n rho (fun x => f (x * originalReduction n A)) z := by
  simp only [graphLift, graphNumerator_inverse_action, periodize_invariant]

/-- The identity is expressed through the original bundleMap, with no replacement quotient. -/
theorem graphCandidate_bundleMap_right_translate (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ) :
    graphCandidate n rho f (bundleMap (3 ^ (n + 1)) A z) =
      graphLift n rho (fun x => f (x * originalReduction n A)) z := by
  change graphCandidate n rho f
    (principalProjection (3 ^ (n + 1)) (A⁻¹ • z)) = _
  rw [graphCandidate_projection, graphLift_inverse_action]

/-- An actually invariant cutoff preserves inverse-deck equivariance. -/
theorem cutoffGraphLift_inverse_action (n : ℕ) (rho phi : ℍ → ℝ)
    (f : OriginalGroup n → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (A : IntegralGroup) (z : ℍ) :
    cutoffGraphLift n rho phi f (A⁻¹ • z) =
      cutoffGraphLift n rho phi (fun x => f (x * originalReduction n A)) z := by
  unfold cutoffGraphLift
  rw [hp A⁻¹ z, graphLift_inverse_action]

/-- The cutoff candidate has the same formula on the actual inverse bundle sheet. -/
theorem cutoffGraphCandidate_bundleMap_right_translate (n : ℕ) (rho phi : ℍ → ℝ)
    (f : OriginalGroup n → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (A : IntegralGroup) (z : ℍ) :
    cutoffGraphCandidate n rho phi f hp (bundleMap (3 ^ (n + 1)) A z) =
      cutoffGraphLift n rho phi (fun x => f (x * originalReduction n A)) z := by
  change cutoffGraphCandidate n rho phi f hp
    (principalProjection (3 ^ (n + 1)) (A⁻¹ • z)) = _
  rw [cutoffGraphCandidate_projection]
  exact cutoffGraphLift_inverse_action n rho phi f hp A z

end
end GraphInterpolation.ConcreteEquivarianceV1
