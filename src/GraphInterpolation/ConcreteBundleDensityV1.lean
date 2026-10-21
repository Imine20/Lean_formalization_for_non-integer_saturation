import GraphInterpolation.ConcreteGradientExpansionV1
import InitialGap.PrincipalDeckEnergy

/-!
# The actual original bundle density equals the derived sheet-gradient density

SOURCE_NOT_COMPILED. The general identity is a literal wrapper of the EXISTING
actual integralSheetLift_energy theorem. Its actual Mobius chain rule and
inverse-action cotangent isometry are reused, not assumed or reproved.
The ofComplex bundle function agrees locally with the existing actual sheet
lift. Applying the identity to the actual smooth candidate leaves no gradient
or geometric-density certificate. The final alphabet/bound is selected before
ALL levels, graph data and full integral-group bundle sheets. No integration,
canonical-measure change, graph-energy estimate or spectral gap is claimed.
-/

namespace GraphInterpolation.ConcreteBundleDensityV1

open Set UpperHalfPlane Filter Topology InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalInvariantEnergy20261016 InitialGap.PrincipalCompactEnergy20261016
open InitialGap.PrincipalHyperbolicDifferential20261016
open InitialGap.PrincipalDeckEnergy20261016 InitialGap.PrincipalDeckMeasure20261016
open InitialGap.PrincipalIntegralSheetEnergy20261016
open GraphInterpolation.ConcreteHGMembershipV1 GraphInterpolation.ConcreteGradientExpansionV1
open GraphInterpolation.ConcreteFiniteAlphabetV1 GraphInterpolation.ConcreteCoefficientDerivativeV1
open scoped MatrixGroups BigOperators

noncomputable section

/-- The actual inverse bundle coordinate has the existing sheet lift as its local representative. -/
theorem bundle_function_eventually_sheet (N : ℕ) (F : PrincipalSurface N → ℝ)
    (A : IntegralGroup) (z : ℍ) :
    (fun w : ℂ => F (bundleMap N A (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 (z : ℂ)]
      integralSheetLift N F A := by
  filter_upwards [scalarLift_deck_eventually N A F z] with w hw
  change F (deckMap N A⁻¹ (principalProjection N (UpperHalfPlane.ofComplex w))) = _ at hw
  simpa only [deckMap_projection, bundleMap] using hw

/-- The original geometric density equals the actual real-coordinate inverse-sheet density. -/
theorem bundleMap_energyDensity (N : ℕ) (F : PrincipalSurface N → ℝ)
    (hF : DifferentiableScalar N F) (A : IntegralGroup) (z : ℍ) :
    energyDensity N F hF (bundleMap N A z) =
      cotangentNormSq z (gradientCoordinates
        (fderiv ℝ (fun w : ℂ => F (bundleMap N A (UpperHalfPlane.ofComplex w))) (z : ℂ))) := by
  rw [(bundle_function_eventually_sheet N F A z).fderiv_eq]
  exact (integralSheetLift_energy N F hF A z).symm

/-- Smoothness of the actual candidate discharges the natural differentiable-scalar hypothesis. -/
theorem actualCandidate_bundle_density (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ) :
    energyDensity (3 ^ (n + 1)) (actualCandidate n Y f)
      (actualCandidate_smoothScalar n Y hY f).differentiable (bundleMap (3 ^ (n + 1)) A z) =
        z.im ^ 2 * Complex.normSq (sheetGradientY n Y f A z) := by
  exact bundleMap_energyDensity (3 ^ (n + 1)) (actualCandidate n Y f)
    (actualCandidate_smoothScalar n Y hY f).differentiable A z

/-- One actual alphabet yields the literal density anchor formula before ALL levels and data. -/
theorem exists_actual_density_anchor (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ (U : Set ℍ) (S : Finset IntegralGroup) (D : ℝ),
      IsOpen U ∧ actualCoreSet Y ⊆ U ∧ 0 ≤ D ∧
      (∀ g ∈ S, ∀ z ∈ actualCoreSet Y, ‖coefficientGradientY Y g z‖ ≤ D) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ), z ∈ actualCoreSet Y →
        energyDensity (3 ^ (n + 1)) (actualCandidate n Y f)
          (actualCandidate_smoothScalar n Y hY f).differentiable (bundleMap (3 ^ (n + 1)) A z) =
            z.im ^ 2 * Complex.normSq ((f (originalReduction n A) : ℂ) * ratioGradientY Y z +
              ∑ g ∈ S, ((f (originalReduction n g * originalReduction n A) - f (originalReduction n A) : ℝ) : ℂ) *
                coefficientGradientY Y g z)) := by
  obtain ⟨U, S, D, hU, hKU, hD, hbound, _, _, _, _, hanchor⟩ :=
    exists_actual_gradient_expansions Y hY
  refine ⟨U, S, D, hU, hKU, hD, hbound, ?_⟩
  intro n f A z hz
  rw [actualCandidate_bundle_density n Y hY f A z, hanchor n f A z hz]

end
end GraphInterpolation.ConcreteBundleDensityV1
