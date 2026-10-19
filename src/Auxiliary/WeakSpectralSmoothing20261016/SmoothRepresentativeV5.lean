import Auxiliary.WeakSpectralSmoothing20261016.SmoothOutputV7
import Auxiliary.WeakSpectralSmoothing20261016.KernelWeakTestsV5

noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016
open InitialGap.PrincipalCompactEnergy20261016 InitialGap.PrincipalInvariantEnergy20261016

lemma pointwiseRegularizer_smoothScalar (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) : SmoothScalar N (pointwiseRegularizer N hR f) := by
  intro z
  have hs : ContDiffAt ℝ ∞ (coordinateOutput N hR f) (z.re,z.im) := (coordinateOutput_contDiffOn N hR f).contDiffAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos)
  have hp : ContDiffAt ℝ ∞ (fun u : ℂ => (u.re,u.im)) (z : ℂ) :=
    Complex.reCLM.contDiff.contDiffAt.prodMk Complex.imCLM.contDiff.contDiffAt
  have hh := hs.comp (z : ℂ) hp
  exact hh

/-- The genuine C-infinity output represents the original L2 regularizer. -/
lemma regularizer_ae_smoothRepresentative (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) :
    SmoothScalar N (pointwiseRegularizer N hR f) ∧
      (∀ᵐ q ∂principalBundleMeasure N, regularizer N hR f q = pointwiseRegularizer N hR f q) := by
  refine ⟨pointwiseRegularizer_smoothScalar N hR f, ?_⟩
  filter_upwards [regularizer_ae_integral N hR f] with q hq
  rw [hq,pointwiseRegularizer_integral]

#print axioms pointwiseRegularizer_smoothScalar
#print axioms regularizer_ae_smoothRepresentative
end Auxiliary.WeakSpectralSmoothing20261016
