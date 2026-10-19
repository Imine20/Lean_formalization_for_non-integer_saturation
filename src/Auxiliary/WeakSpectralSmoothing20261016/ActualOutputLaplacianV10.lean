import Auxiliary.WeakSpectralSmoothing20261016.SeedLogDerivativesV9
import Auxiliary.WeakSpectralSmoothing20261016.OutputCoordinatesV4

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.PrincipalClosedGradient20261016 InitialGap.CanonicalUnfolding20261016
open InitialGap.SphericalMultiplier20261016

/-- Genuine output Laplacian integral for the actual original L2 regularizer.
No weak equation, output regularity assumption, or Green premise is used. -/
lemma coordinateOutput_laplacian_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) (z : ℍ) :
    hyperbolicLaplacian (coordinateOutput N hR f) z =
      ∫ w, f (principalProjection N w) *
        hyperbolicLaplacian (normalizedSeedCoordinates R z) w ∂halfPlaneArea := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let p : ℝ × ℝ := (z.re,Real.log z.im)
  let cx : ℝ → ℝ × ℝ := fun t => (t,p.2)
  let cy : ℝ → ℝ × ℝ := fun t => (p.1,t)
  let X := fun a => quotientLogLift N f a *
    parameterDerivative (parameterDerivative (logCurveSeed R cx)) p.1 (-a)
  let Y := fun a => quotientLogLift N f a *
    parameterDerivative (parameterDerivative (logCurveSeed R cy)) p.2 (-a)
  let D := fun a => quotientLogLift N f a * parameterDerivative (logCurveSeed R cy) p.2 (-a)
  have hX : Integrable X logArea :=
    (logCurveSeed_derivative_integrable N hR (Lp.stronglyMeasurable f) hi cx
      (contDiff_id.prodMk contDiff_const) p.1).2
  have hY : Integrable Y logArea :=
    (logCurveSeed_derivative_integrable N hR (Lp.stronglyMeasurable f) hi cy
      (contDiff_const.prodMk contDiff_id) p.2).2
  have hD : Integrable D logArea :=
    (logCurveSeed_derivative_integrable N hR (Lp.stronglyMeasurable f) hi cy
      (contDiff_const.prodMk contDiff_id) p.2).1
  have hout : logPullback (coordinateOutput N hR f) =
      fun p => ambientAverage R (logPlane p) (fun w => f (principalProjection N w)) :=
    funext (coordinateOutput_logPullback_unfold N hR f)
  have hmain : hyperbolicLaplacian (coordinateOutput N hR f) z =
      -(z.im^2 * (∫ a, X a ∂logArea) + (∫ a, Y a ∂logArea) - ∫ a, D a ∂logArea) := by
    rw [logPullback_laplacian (coordinateOutput_contDiffOn N hR f),hout,
      ambientAverage_log_partialXX_integral N hR (Lp.stronglyMeasurable f) hi,
      ambientAverage_log_partialYY_integral N hR (Lp.stronglyMeasurable f) hi,
      ambientAverage_log_curve_deriv N hR (Lp.stronglyMeasurable f) hi
        (fun t => (z.re,t)) (contDiff_const.prodMk contDiff_id)]
  rw [hmain]
  have hcombine : -(z.im^2 * (∫ a, X a ∂logArea) + (∫ a, Y a ∂logArea) - ∫ a, D a ∂logArea) =
      ∫ a, -(z.im^2 * X a + Y a - D a) ∂logArea := by
    have hsum := integral_add (hX.const_mul (z.im^2)) hY
    have hsub := integral_sub ((hX.const_mul (z.im^2)).add hY) hD
    simp only [Pi.add_apply,Pi.sub_apply] at hsum hsub
    rw [integral_neg,hsub,hsum,integral_const_mul]
  rw [hcombine]
  have hseed : (∫ a, -(z.im^2 * X a + Y a - D a) ∂logArea) =
      ∫ a, quotientLogLift N f a *
        hyperbolicLaplacian (normalizedSeedCoordinates R z) (logPlane a) ∂logArea := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun a => by
      dsimp only [X,Y,D,cx,cy]
      rw [logCurveSeed_secondX,logCurveSeed_secondY,logCurveSeed_firstY]
      have hl := logPullback_laplacian (normalizedSeedCoordinates_contDiffOn R (logPlane a)) z
      have hb := normalizedSeed_bilateral_laplacian R z (logPlane a)
      change hyperbolicLaplacian (normalizedSeedCoordinates R (logPlane a)) z =
        hyperbolicLaplacian (normalizedSeedCoordinates R z) (logPlane a) at hb
      rw [← hb,hl]
      dsimp only [p]
      ring)
  rw [hseed]
  have hm := logCoordinates.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := halfPlaneArea) (fun a => quotientLogLift N f a *
      hyperbolicLaplacian (normalizedSeedCoordinates R z) (logPlane a))
  change (∫ a, quotientLogLift N f a *
    hyperbolicLaplacian (normalizedSeedCoordinates R z) (logPlane a) ∂logArea) = _ at hm
  rw [hm]
  apply integral_congr_ae
  exact Eventually.of_forall (fun w => by
    have hw : logPlane (logCoordinates w) = w := logCoordinates.symm_apply_apply w
    change f (principalProjection N (logPlane (logCoordinates w))) *
      hyperbolicLaplacian (normalizedSeedCoordinates R z) (logPlane (logCoordinates w)) = _
    rw [hw])

#print axioms coordinateOutput_laplacian_integral
end Auxiliary.WeakSpectralSmoothing20261016
