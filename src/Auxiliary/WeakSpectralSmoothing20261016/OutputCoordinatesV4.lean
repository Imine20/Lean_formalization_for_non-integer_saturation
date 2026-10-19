import Auxiliary.WeakSpectralSmoothing20261016.SmoothRepresentativeV5
import Auxiliary.WeakSpectralSmoothing20261016.LogLaplacianV4

noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016

lemma coordinateOutput_actual (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) (z : ℍ) :
    coordinateOutput N hR f (z.re,z.im) =
      pointwiseRegularizer N hR f (principalProjection N z) := by
  unfold coordinateOutput
  change pointwiseRegularizer N hR f
    (principalProjection N (UpperHalfPlane.ofComplex (z : ℂ))) = _
  rw [UpperHalfPlane.ofComplex_apply]

lemma coordinateOutput_logPullback (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) (p : ℝ × ℝ) :
    logPullback (coordinateOutput N hR f) p =
      pointwiseRegularizer N hR f (principalProjection N (logPlane p)) :=
  coordinateOutput_actual N hR f (logPlane p)

lemma coordinateOutput_logPullback_unfold (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) (p : ℝ × ℝ) :
    logPullback (coordinateOutput N hR f) p =
      ambientAverage R (logPlane p) (fun w => f (principalProjection N w)) := by
  rw [coordinateOutput_logPullback,pointwiseRegularizer_integral,
    kernelRow_integral_unfold N hR _ (Lp.stronglyMeasurable f)]

#print axioms coordinateOutput_logPullback_unfold
end Auxiliary.WeakSpectralSmoothing20261016
