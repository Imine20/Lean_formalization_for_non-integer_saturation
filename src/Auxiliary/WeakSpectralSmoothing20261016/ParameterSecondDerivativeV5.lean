import Auxiliary.WeakSpectralSmoothing20261016.ParameterDerivativeV5

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016

def parameterDerivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G → ℝ) (p : ℝ) (x : G) : ℝ :=
  fderiv ℝ (Function.uncurry g) (p,x) (1,0)

lemma parameter_convolution_second_deriv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {f : G → ℝ} {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G}
    (hs : IsOpen s) (hK : IsCompact K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0)
    (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ Set.univ))
    {p : ℝ} (hp : p ∈ s) :
    deriv (deriv (fun t => convolution f (g t) (ContinuousLinearMap.mul ℝ ℝ) μ 0)) p =
      ∫ a, f a * parameterDerivative (parameterDerivative g) p (-a) ∂μ := by
  let dg := parameterDerivative g
  have hdg : ContDiffOn ℝ ∞ (Function.uncurry dg) (s ×ˢ Set.univ) :=
    (hg.fderiv_of_isOpen (hs.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
  have hdz : ∀ t x, t ∈ s → x ∉ K → dg t x = 0 := by
    intro t x ht hx
    change fderiv ℝ (Function.uncurry g) (t,x) (1,0) = 0
    rw [parameter_fderiv_zero hs hK.isClosed hz ht hx]
    rfl
  have hfirst : ∀ t ∈ s, deriv (fun r => convolution f (g r)
      (ContinuousLinearMap.mul ℝ ℝ) μ 0) t =
      convolution f (dg t) (ContinuousLinearMap.mul ℝ ℝ) μ 0 := by
    intro t ht
    rw [(parameter_convolution_hasDerivAt hs hK hz hf (hg.of_le (by simp)) ht).deriv,
      convolution_mul]
    simp only [zero_sub,dg,parameterDerivative]
  have he : deriv (fun t => convolution f (g t) (ContinuousLinearMap.mul ℝ ℝ) μ 0) =ᶠ[𝓝 p]
      fun t => convolution f (dg t) (ContinuousLinearMap.mul ℝ ℝ) μ 0 := by
    filter_upwards [hs.mem_nhds hp] with t ht
    exact hfirst t ht
  rw [he.deriv_eq]
  exact (parameter_convolution_hasDerivAt hs hK hdz hf (hdg.of_le (by simp)) hp).deriv

#print axioms parameter_convolution_second_deriv
end Auxiliary.WeakSpectralSmoothing20261016
