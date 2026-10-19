import Auxiliary.WeakSpectralSmoothing20261016.KernelRowsV2
import InitialGap.PrincipalClosedGradient

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016

/-- The actual canonical-area row as a vector in the original scalar L2. -/
def kernelRowL2 (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) :
    ScalarL2 N := (kernelRow_memLp N hR q 2).toLp (kernelRow N R q)

/-- Each point evaluation is bounded on ALL original scalar L2 vectors. -/
def radialEvaluation (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) :
    ScalarL2 N →L[ℝ] ℝ := innerSL ℝ (kernelRowL2 N hR q)

/-- A concrete pointwise regularizer. Global L2 boundedness and smoothness of the
output remain to be proved; this definition does not assert either conclusion. -/
def pointwiseRegularizer (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) :
    ScalarL2 N →ₗ[ℝ] (PrincipalSurface N → ℝ) where
  toFun f q := radialEvaluation N hR q f
  map_add' f g := by funext q; exact map_add (radialEvaluation N hR q) f g
  map_smul' c f := by funext q; exact map_smul (radialEvaluation N hR q) c f

lemma radialEvaluation_bound (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) (f : ScalarL2 N) :
    ‖radialEvaluation N hR q f‖ ≤ ‖kernelRowL2 N hR q‖ * ‖f‖ :=
  by
    change ‖inner ℝ (kernelRowL2 N hR q) f‖ ≤ _
    exact norm_inner_le_norm (kernelRowL2 N hR q) f

lemma pointwiseRegularizer_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) (f : ScalarL2 N) :
    pointwiseRegularizer N hR f q = ∫ r, kernelRow N R q r * f r ∂principalBundleMeasure N := by
  change inner ℝ (kernelRowL2 N hR q) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernelRow_memLp N hR q 2).coeFn_toLp] with r hr
  simp only [RCLike.inner_apply, conj_trivial]
  change f r * ((kernelRow_memLp N hR q 2).toLp (kernelRow N R q)) r = _
  rw [hr, mul_comm]

#print axioms pointwiseRegularizer_integral
end Auxiliary.WeakSpectralSmoothing20261016
