import Auxiliary.WeakSpectralSmoothing20261016.ParameterSecondDerivativeV5

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016

lemma parameterDerivative_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (parameterDerivative g)) (s ×ˢ Set.univ) :=
  (hg.fderiv_of_isOpen (hs.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const

lemma parameterDerivative_zero_off {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G} (hs : IsOpen s) (hK : IsClosed K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0) :
    ∀ p x, p ∈ s → x ∉ K → parameterDerivative g p x = 0 := by
  intro p x hp hx
  unfold parameterDerivative
  rw [parameter_fderiv_zero hs hK hz hp hx]
  rfl

lemma parameterDerivative_mul_integrable {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {f : G → ℝ} {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G}
    (hs : IsOpen s) (hK : IsCompact K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0) (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ Set.univ))
    {p : ℝ} (hp : p ∈ s) :
    Integrable (fun a => f a * parameterDerivative g p (-a)) μ := by
  have hcs : HasCompactSupport (parameterDerivative g p) :=
    HasCompactSupport.intro hK (fun x hx => parameterDerivative_zero_off hs hK.isClosed hz p x hp hx)
  have hc : Continuous (parameterDerivative g p) := by
    apply (parameterDerivative_contDiffOn hs hg).continuousOn.comp_continuous (Continuous.prodMk_right p)
    intro x
    exact ⟨hp,Set.mem_univ x⟩
  have hi := hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hc (0 : G)
  change Integrable (fun a => f a * parameterDerivative g p (0-a)) μ at hi
  simpa only [zero_sub] using hi

lemma parameterSecondDerivative_mul_integrable {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {f : G → ℝ} {g : ℝ → G → ℝ} {s : Set ℝ} {K : Set G}
    (hs : IsOpen s) (hK : IsCompact K)
    (hz : ∀ p x, p ∈ s → x ∉ K → g p x = 0) (hf : LocallyIntegrable f μ)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ Set.univ))
    {p : ℝ} (hp : p ∈ s) :
    Integrable (fun a => f a * parameterDerivative (parameterDerivative g) p (-a)) μ :=
  parameterDerivative_mul_integrable hs hK (parameterDerivative_zero_off hs hK.isClosed hz)
    hf (parameterDerivative_contDiffOn hs hg) hp

lemma parameterDerivative_eq_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) (p : ℝ) (a : G) :
    parameterDerivative g p a = deriv (fun t => g t a) p := by
  have hd := ((hg.differentiable (by simp)) (p,a)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => (t,a)) ((1,0) : ℝ × G) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p a)
  exact (hd.comp_hasDerivAt p ht).deriv.symm

lemma parameterSecondDerivative_eq_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) (p : ℝ) (a : G) :
    parameterDerivative (parameterDerivative g) p a = deriv (deriv (fun t => g t a)) p := by
  have hdg : ContDiff ℝ ∞ (Function.uncurry (parameterDerivative g)) := by
    have h := parameterDerivative_contDiffOn (g := g) isOpen_univ hg.contDiffOn
    simpa only [Set.univ_prod_univ,contDiffOn_univ] using h
  rw [parameterDerivative_eq_deriv hdg]
  have he : (fun t => parameterDerivative g t a) = deriv (fun t => g t a) :=
    funext (fun t => parameterDerivative_eq_deriv hg t a)
  rw [he]

#print axioms parameterSecondDerivative_eq_deriv
#print axioms parameterSecondDerivative_mul_integrable
end Auxiliary.WeakSpectralSmoothing20261016
