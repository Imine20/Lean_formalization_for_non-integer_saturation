import InitialGap.ActualRegularizerSubsequenceV5
import InitialGap.ActualSharpCoefficientLimitV5
import Auxiliary.WeakSpectralSmoothing20261016.SmoothRepresentativeV5

open MeasureTheory UpperHalfPlane Filter
open scoped ContDiff Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open AnalyticDensity20261016 PrincipalClosedGradient20261016
open Auxiliary.WeakSpectralSmoothing20261016 WeakPretraceLimit20261016

lemma coordinateOutput_at_halfPlane (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r)
    (f : ScalarL2 N) (z : ℍ) :
    coordinateOutput N hr f (z.re,z.im) =
      pointwiseRegularizer N hr f (principalProjection N z) := by
  unfold coordinateOutput
  have he : (⟨z.re,z.im⟩ : ℂ) = (z : ℂ) := Complex.eta z
  rw [he, UpperHalfPlane.ofComplex_apply]

/-- The actually proved original-L2 smooth output, in the existing pretrace API.
Invariance is derived by quotient projection; no PDE is asserted here. -/
def actualSmoothInvariant (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r)
    (f : ScalarL2 N) : SmoothInvariant N where
  ambient := coordinateOutput N hr f
  smooth := coordinateOutput_contDiffOn N hr f
  invariant := by
    intro g z
    rw [coordinateOutput_at_halfPlane, coordinateOutput_at_halfPlane, principalProjection_smul]

lemma actualSmoothInvariant_descent (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r)
    (f : ScalarL2 N) :
    (actualSmoothInvariant N hr f).descent = pointwiseRegularizer N hr f := by
  funext q
  induction q using Quotient.inductionOn with | h z =>
    exact coordinateOutput_at_halfPlane N hr f z

/-- Actual smooth approximants of every original L2 vector, at concrete radii. -/
def actualSmoothApproximation (N : ℕ) [NeZero N] (f : ScalarL2 N) (n : ℕ) :
    SmoothInvariant N := actualSmoothInvariant N (approximationRadius_pos n) f

lemma actualSmoothApproximation_agreement (N : ℕ) [NeZero N] (f : ScalarL2 N) (n : ℕ) :
    (actualApproximation N f n : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N]
      (actualSmoothApproximation N f n).descent := by
  rw [actualSmoothApproximation, actualSmoothInvariant_descent]
  exact actualApproximation_agreement N f n

/-- Instantiated strong L2 and actual smooth AE approximation. The separate
same-lambda PDE parent is the only missing analytic field for the multiplier. -/
theorem actualSmoothApproximation_strong_and_ae (N : ℕ) [NeZero N] (f : ScalarL2 N) :
    Tendsto (actualApproximation N f) atTop (𝓝 f) ∧
      ∀ n, (actualApproximation N f n : PrincipalSurface N → ℝ)
        =ᵐ[principalBundleMeasure N] (actualSmoothApproximation N f n).descent :=
  ⟨actualApproximation_strong N f, actualSmoothApproximation_agreement N f⟩

end InitialGap.FinitePretrace20261016
