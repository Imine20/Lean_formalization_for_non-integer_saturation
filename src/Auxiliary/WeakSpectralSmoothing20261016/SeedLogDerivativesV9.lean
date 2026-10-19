import Auxiliary.WeakSpectralSmoothing20261016.LogDerivativeIntegralV11
import Auxiliary.WeakSpectralSmoothing20261016.LogLaplacianV4
import Auxiliary.WeakSpectralSmoothing20261016.RadialLaplacianV4

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.SphericalMultiplier20261016

def normalizedSeedCoordinates (R : ℝ) (w : ℍ) (p : ℝ × ℝ) : ℝ :=
  ambientSeed R w p / (∫ v, smoothSeed R I v ∂halfPlaneArea)

lemma normalizedSeedCoordinates_contDiffOn (R : ℝ) (w : ℍ) :
    ContDiffOn ℝ ∞ (normalizedSeedCoordinates R w) upperCoordinateDomain :=
  (ambientSeed_smooth R w).div_const _

lemma logCurveSeed_coordinates (R : ℝ) (c : ℝ → ℝ × ℝ) (t : ℝ) (a : ℝ × ℝ) :
    logCurveSeed R c t (-a) = logPullback (normalizedSeedCoordinates R (logPlane a)) (c t) := by
  unfold logCurveSeed logPullback normalizedSeedCoordinates
  rw [neg_neg]
  change normalizedSeed R (logPlane (c t)) (logPlane a) =
    ambientSeed R (logPlane a) ((logPlane (c t)).re,(logPlane (c t)).im) / _
  rw [ambientSeed_actual,normalizedSeed,seed_mass_center,smoothSeed_symm R (logPlane (c t))]

lemma logCurveSeed_secondX (R : ℝ) (p a : ℝ × ℝ) :
    parameterDerivative (parameterDerivative (logCurveSeed R (fun t => (t,p.2)))) p.1 (-a) =
      partialXX (logPullback (normalizedSeedCoordinates R (logPlane a))) p := by
  rw [parameterSecondDerivative_eq_deriv
    (logCurveSeed_contDiff R (fun t => (t,p.2)) (contDiff_id.prodMk contDiff_const))]
  have he : (fun t => logCurveSeed R (fun t => (t,p.2)) t (-a)) =
      fun t => logPullback (normalizedSeedCoordinates R (logPlane a)) (t,p.2) :=
    funext (fun t => logCurveSeed_coordinates R _ t a)
  rw [he]
  rfl

lemma logCurveSeed_secondY (R : ℝ) (p a : ℝ × ℝ) :
    parameterDerivative (parameterDerivative (logCurveSeed R (fun t => (p.1,t)))) p.2 (-a) =
      partialYY (logPullback (normalizedSeedCoordinates R (logPlane a))) p := by
  rw [parameterSecondDerivative_eq_deriv
    (logCurveSeed_contDiff R (fun t => (p.1,t)) (contDiff_const.prodMk contDiff_id))]
  have he : (fun t => logCurveSeed R (fun t => (p.1,t)) t (-a)) =
      fun t => logPullback (normalizedSeedCoordinates R (logPlane a)) (p.1,t) :=
    funext (fun t => logCurveSeed_coordinates R _ t a)
  rw [he]
  rfl

lemma logCurveSeed_firstY (R : ℝ) (p a : ℝ × ℝ) :
    parameterDerivative (logCurveSeed R (fun t => (p.1,t))) p.2 (-a) =
      deriv (fun t => logPullback (normalizedSeedCoordinates R (logPlane a)) (p.1,t)) p.2 := by
  rw [parameterDerivative_eq_deriv
    (logCurveSeed_contDiff R (fun t => (p.1,t)) (contDiff_const.prodMk contDiff_id))]
  have he : (fun t => logCurveSeed R (fun t => (p.1,t)) t (-a)) =
      fun t => logPullback (normalizedSeedCoordinates R (logPlane a)) (p.1,t) :=
    funext (fun t => logCurveSeed_coordinates R _ t a)
  rw [he]

#print axioms logCurveSeed_secondX
#print axioms logCurveSeed_secondY
end Auxiliary.WeakSpectralSmoothing20261016
