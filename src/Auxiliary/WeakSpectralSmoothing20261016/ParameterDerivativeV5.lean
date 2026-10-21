import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016

/-- A compactly supported parameter derivative is zero off the same fixed compact set. -/
lemma parameter_fderiv_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G}
    (hs : IsOpen s) (hK : IsClosed K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0)
    {p : ℝ} {x : G} (hp : p ∈ s) (hx : x ∉ K) :
    fderiv ℝ (Function.uncurry g) (p,x) = 0 := by
  apply (hasFDerivAt_zero_of_eventually_const (0 : ℝ) _).fderiv
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hs.mem_nhds hp) (hK.isOpen_compl.mem_nhds hx)]
  rintro ⟨t,a⟩ ⟨ht,ha⟩
  exact hz t a ht ha

/-- True derivative integral, using Mathlib's proved compact-support domination theorem. -/
lemma parameter_convolution_hasDerivAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {f : G → ℝ} {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G}
    (hs : IsOpen s) (hK : IsCompact K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0)
    (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ Set.univ))
    {p : ℝ} (hp : p ∈ s) :
    HasDerivAt (fun t => convolution f (g t) (ContinuousLinearMap.mul ℝ ℝ) μ 0)
      (∫ a, f a * fderiv ℝ (Function.uncurry g) (p,-a) (1,0) ∂μ) p := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hasFDerivAt_convolution_right_with_param L hs hK hz hf hg (p,0) hp
  have ht : HasDerivAt (fun t : ℝ => (t,(0 : G))) (1,0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p 0)
  have hc := hd.comp_hasDerivAt p ht
  let dg : G → (ℝ × G →L[ℝ] ℝ) := fun x => fderiv ℝ (Function.uncurry g) (p,x)
  have hcs : HasCompactSupport dg := HasCompactSupport.intro hK
    (fun x hx => parameter_fderiv_zero hs hK.isClosed hz hp hx)
  have hcont : Continuous dg := by
    apply (hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl).comp_continuous
      (Continuous.prodMk_right p)
    intro x
    exact ⟨hp,Set.mem_univ x⟩
  have hint := hcs.convolutionExists_right (L.precompR (ℝ × G)) hf hcont (0 : G)
  have he : convolution f dg (L.precompR (ℝ × G)) μ 0 (1,0) =
      ∫ a, f a * fderiv ℝ (Function.uncurry g) (p,-a) (1,0) ∂μ := by
    rw [convolution_def,ContinuousLinearMap.integral_apply hint]
    simp only [zero_sub,dg,L,ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply']
  change HasDerivAt (fun t => convolution f (g t) L μ 0)
    (convolution f dg (L.precompR (ℝ × G)) μ 0 (1,0)) p at hc
  rw [he] at hc
  exact hc

#print axioms parameter_convolution_hasDerivAt
end Auxiliary.WeakSpectralSmoothing20261016
