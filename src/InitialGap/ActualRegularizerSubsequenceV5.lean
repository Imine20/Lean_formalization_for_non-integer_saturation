import InitialGap.ActualL2SubsequenceV2
import Auxiliary.WeakSpectralSmoothing20261016.StrongApproximationV5
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1000000
noncomputable section
namespace InitialGap.WeakPretraceLimit20261016
open AnalyticDensity20261016 PrincipalClosedGradient20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- Concrete strictly positive radii; no selection or arbitrary convergence premise. -/
def approximationRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma approximationRadius_pos (n : ℕ) : 0 < approximationRadius n := by
  unfold approximationRadius
  positivity

lemma approximationRadius_tendsto :
    Tendsto approximationRadius atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall approximationRadius_pos

/-- Actual original-L2 normalized regularizer at the concrete positive radii. -/
def actualApproximation (N : ℕ) [NeZero N] (f : ScalarL2 N) (n : ℕ) : ScalarL2 N :=
  regularizer N (approximationRadius_pos n) f

lemma actualApproximation_strong (N : ℕ) [NeZero N] (f : ScalarL2 N) :
    Tendsto (actualApproximation N f) atTop (𝓝 f) := by
  have h := (regularizer_strong_tendsto N f).comp approximationRadius_tendsto
  apply h.congr'
  exact Eventually.of_forall (fun n => by
    simp only [Function.comp_apply, regularizerAt, dif_pos (approximationRadius_pos n),
      actualApproximation])

lemma actualApproximation_agreement (N : ℕ) [NeZero N] (f : ScalarL2 N) (n : ℕ) :
    (actualApproximation N f n : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N]
      pointwiseRegularizer N (approximationRadius_pos n) f := by
  exact (pointwiseRegularizer_memLp N (approximationRadius_pos n) f).coeFn_toLp

/-- Instantiated genuine AE subsequence for the actual regularizer on ALL original
L2 inputs, hence also original scalar inclusions. No smoothness/PDE premise. -/
theorem actualRegularizer_ae_subsequence (N : ℕ) [NeZero N] (f : ScalarL2 N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ q ∂principalBundleMeasure N,
      Tendsto (fun n => pointwiseRegularizer N (approximationRadius_pos (φ n)) f q)
        atTop (𝓝 (f q)) :=
  exists_ae_representative_subsequence
    (μ := principalBundleMeasure N) (f := actualApproximation N f) (g := f)
    (U := fun n => pointwiseRegularizer N (approximationRadius_pos n) f)
    (actualApproximation_strong N f) (actualApproximation_agreement N f)

end InitialGap.WeakPretraceLimit20261016
