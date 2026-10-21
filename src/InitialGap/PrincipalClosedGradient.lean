import InitialGap.PrincipalGradientClosability
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section
open MeasureTheory Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalClosedGradient20261016
open AnalyticDensity20261016 PrincipalL2GradientDomain20261016
open PrincipalGradientOperator20261016 PrincipalGradientClosability20261016
open PrincipalCompactEnergy20261016 PrincipalInvariantEnergy20261016

abbrev ScalarL2 (N : ℕ) [NeZero N] := Lp ℝ 2 (principalBundleMeasure N)
abbrev VectorL2 (N : ℕ) [NeZero N] := Lp ℂ 2 (principalBundleMeasure N)

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- The actual original gradient graph, with its actual scalar inclusion. -/
def coreGraphMap : scalarL2Core N →ₗ[ℝ] ScalarL2 N × VectorL2 N :=
  (scalarL2Core N).subtype.prod (l2GradientOperator N)

def coreGraph : Submodule ℝ (ScalarL2 N × VectorL2 N) :=
  LinearMap.range (coreGraphMap N)

/-- Genuine topological closure, not a supplied closed-graph certificate. -/
def closedGraph : Submodule ℝ (ScalarL2 N × VectorL2 N) :=
  (coreGraph N).topologicalClosure

theorem closedGraph_isClosed : IsClosed (closedGraph N : Set (ScalarL2 N × VectorL2 N)) :=
  (coreGraph N).isClosed_topologicalClosure

theorem coreGraph_mem (u : scalarL2Core N) :
    ((u : ScalarL2 N), l2GradientOperator N u) ∈ closedGraph N :=
  (coreGraph N).le_topologicalClosure ⟨u, rfl⟩

/-- Actual graph closability removes every nonzero vertical limit. -/
theorem closedGraph_vertical_zero (g : VectorL2 N)
    (hg : (0,g) ∈ closedGraph N) : g = 0 := by
  change (0,g) ∈ closure (coreGraph N : Set (ScalarL2 N × VectorL2 N)) at hg
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp hg
  have hx : ∀ j, ∃ u : scalarL2Core N, coreGraphMap N u = p j := hp
  choose u hu using hx
  rw [nhds_prod_eq] at hlim
  have hscalar : Tendsto (fun j => (u j : ScalarL2 N)) atTop (𝓝 0) := by
    convert hlim.fst using 1
    funext j
    exact congrArg Prod.fst (hu j)
  have hgradient : Tendsto (fun j => l2GradientOperator N (u j)) atTop (𝓝 g) := by
    convert hlim.snd using 1
    funext j
    exact congrArg Prod.snd (hu j)
  exact l2GradientOperator_closable N u g hscalar hgradient

def firstProjection : closedGraph N →ₗ[ℝ] ScalarL2 N :=
  (LinearMap.fst ℝ (ScalarL2 N) (VectorL2 N)).comp (closedGraph N).subtype

theorem firstProjection_injective : Function.Injective (firstProjection N) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · have hz : x.val - y.val = (0,x.val.2-y.val.2) := by
      apply Prod.ext
      · exact sub_eq_zero.mpr h
      · rfl
    have hv : (0,x.val.2-y.val.2) ∈ closedGraph N := hz ▸ (closedGraph N).sub_mem x.property y.property
    exact sub_eq_zero.mp (closedGraph_vertical_zero N _ hv)

/-- Actual closed-gradient domain as a subspace of the original scalar L2. -/
def closedDomain : Submodule ℝ (ScalarL2 N) := LinearMap.range (firstProjection N)

def graphDomainEquiv : closedGraph N ≃ₗ[ℝ] closedDomain N :=
  LinearEquiv.ofInjective (firstProjection N) (firstProjection_injective N)

/-- The closed gradient is derived from the inverse of the proved projection equivalence. -/
def closedGradient : closedDomain N →ₗ[ℝ] VectorL2 N :=
  ((LinearMap.snd ℝ (ScalarL2 N) (VectorL2 N)).comp (closedGraph N).subtype).comp
    (graphDomainEquiv N).symm.toLinearMap

theorem inverseGraph_fst (u : closedDomain N) :
    ((graphDomainEquiv N).symm u).val.1 = (u : ScalarL2 N) :=
  congrArg Subtype.val ((graphDomainEquiv N).apply_symm_apply u)

theorem inverseGraph_pair (u : closedDomain N) :
    ((graphDomainEquiv N).symm u).val = ((u : ScalarL2 N),closedGradient N u) := by
  apply Prod.ext
  · exact inverseGraph_fst N u
  · rfl

theorem closedGradient_graph (p : ScalarL2 N × VectorL2 N) :
    p ∈ closedGraph N ↔ ∃ u : closedDomain N, (u : ScalarL2 N) = p.1 ∧ closedGradient N u = p.2 := by
  constructor
  · intro hp
    let x : closedGraph N := ⟨p,hp⟩
    refine ⟨graphDomainEquiv N x,rfl,?_⟩
    change (((graphDomainEquiv N).symm (graphDomainEquiv N x)).val).2 = p.2
    rw [(graphDomainEquiv N).symm_apply_apply]
  · rintro ⟨u,hu,hg⟩
    have h := ((graphDomainEquiv N).symm u).property
    rwa [inverseGraph_pair N u, hu, hg, Prod.eta] at h

def coreLift (u : scalarL2Core N) : closedDomain N :=
  graphDomainEquiv N ⟨((u : ScalarL2 N),l2GradientOperator N u),coreGraph_mem N u⟩

@[simp] theorem coreLift_scalar (u : scalarL2Core N) :
    (coreLift N u : ScalarL2 N) = (u : ScalarL2 N) := rfl

@[simp] theorem closedGradient_coreLift (u : scalarL2Core N) :
    closedGradient N (coreLift N u) = l2GradientOperator N u := by
  change (((graphDomainEquiv N).symm (graphDomainEquiv N _)).val).2 = _
  rw [(graphDomainEquiv N).symm_apply_apply]

theorem closedDomain_dense : Dense (closedDomain N : Set (ScalarL2 N)) := by
  apply (scalarL2Core_dense N).mono
  intro u hu
  exact (coreLift N ⟨u,hu⟩).property

/-- Nonnegative quadratic energy of the genuine extended gradient. -/
def closedEnergy (u : closedDomain N) : ℝ := ‖closedGradient N u‖ ^ 2

theorem closedEnergy_nonneg (u : closedDomain N) : 0 ≤ closedEnergy N u := sq_nonneg _

theorem closedEnergy_smul (r : ℝ) (u : closedDomain N) :
    closedEnergy N (r • u) = r ^ 2 * closedEnergy N u := by
  simp only [closedEnergy, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem closedEnergy_parallelogram (u v : closedDomain N) :
    closedEnergy N (u+v) + closedEnergy N (u-v) = 2*(closedEnergy N u + closedEnergy N v) := by
  simpa only [closedEnergy,map_add,map_sub,pow_two] using
    parallelogram_law_with_norm ℝ (closedGradient N u) (closedGradient N v)

theorem closedEnergy_core (f : compactSmoothSpace N) :
    ENNReal.ofReal (closedEnergy N (coreLift N (scalarCoreEquiv N f))) = dirichletEnergy N f f.property.1.differentiable := by
  rw [closedEnergy,closedGradient_coreLift,l2GradientOperator_scalarCoreEquiv]
  exact (dirichletEnergy_eq_gradientOperator N (show 3 ≤ N from Fact.out) f).symm

/-- Completeness of the actual closed graph in the Banach product (whose norm is max). -/
instance closedGraph_complete : CompleteSpace (closedGraph N) := by
  unfold closedGraph
  infer_instance

/-- Closedness yields the two-component closed-form convergence criterion. -/
theorem closedGradient_limit (u : ℕ → closedDomain N) (f : ScalarL2 N) (g : VectorL2 N)
    (hf : Tendsto (fun j => (u j : ScalarL2 N)) atTop (𝓝 f))
    (hg : Tendsto (fun j => closedGradient N (u j)) atTop (𝓝 g)) :
    ∃ v : closedDomain N, (v : ScalarL2 N) = f ∧ closedGradient N v = g := by
  apply (closedGradient_graph N (f,g)).mp
  apply (closedGraph_isClosed N).mem_of_tendsto (hf.prodMk_nhds hg)
  apply Eventually.of_forall
  intro j
  exact (closedGradient_graph N _).mpr ⟨u j,rfl,rfl⟩

/-- A form-Cauchy sequence converges in both the scalar and gradient norms. -/
theorem closed_form_complete (u : ℕ → closedDomain N)
    (hu : CauchySeq (fun j => (u j : ScalarL2 N)))
    (hg : CauchySeq (fun j => closedGradient N (u j))) :
    ∃ v : closedDomain N,
      Tendsto (fun j => (u j : ScalarL2 N)) atTop (𝓝 (v : ScalarL2 N)) ∧
      Tendsto (fun j => closedGradient N (u j)) atTop (𝓝 (closedGradient N v)) := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hg
  obtain ⟨v,hv,hvg⟩ := closedGradient_limit N u f g hf hg
  exact ⟨v,by simpa [hv] using hf,by simpa [hvg] using hg⟩


/-- The genuine symmetric bilinear form underlying the energy. -/
def closedEnergyBilin : LinearMap.BilinForm ℝ (closedDomain N) :=
  (innerₗ (VectorL2 N)).compl₁₂ (closedGradient N) (closedGradient N)

theorem closedEnergyBilin_symm (u v : closedDomain N) :
    closedEnergyBilin N u v = closedEnergyBilin N v u := by
  change inner ℝ (closedGradient N u) (closedGradient N v) = _
  exact real_inner_comm _ _

theorem closedEnergy_eq_bilinear (u : closedDomain N) :
    closedEnergy N u = closedEnergyBilin N u u := by
  change ‖closedGradient N u‖ ^ 2 = inner ℝ (closedGradient N u) (closedGradient N u)
  rw [real_inner_self_eq_norm_sq]

/-- The graph norm is the inherited Banach product maximum norm. -/
def graphNorm (u : closedDomain N) : ℝ := ‖(graphDomainEquiv N).symm u‖

theorem graphNorm_eq_max (u : closedDomain N) :
    graphNorm N u = max ‖(u : ScalarL2 N)‖ ‖closedGradient N u‖ := by
  change ‖((graphDomainEquiv N).symm u).val‖ = _
  rw [inverseGraph_pair, Prod.norm_def]

/-- The usual square-root quadratic-form norm, without assigning a false
Hilbert structure to the default maximum-norm product. -/
def formNorm (u : closedDomain N) : ℝ :=
  Real.sqrt (‖(u : ScalarL2 N)‖ ^ 2 + closedEnergy N u)

theorem formNorm_nonneg (u : closedDomain N) : 0 ≤ formNorm N u := Real.sqrt_nonneg _

theorem scalar_norm_le_formNorm (u : closedDomain N) :
    ‖(u : ScalarL2 N)‖ ≤ formNorm N u := by
  apply Real.le_sqrt_of_sq_le
  exact le_add_of_nonneg_right (closedEnergy_nonneg N u)

theorem gradient_norm_le_formNorm (u : closedDomain N) :
    ‖closedGradient N u‖ ≤ formNorm N u := by
  apply Real.le_sqrt_of_sq_le
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem graphNorm_le_formNorm (u : closedDomain N) : graphNorm N u ≤ formNorm N u := by
  rw [graphNorm_eq_max]
  exact max_le (scalar_norm_le_formNorm N u) (gradient_norm_le_formNorm N u)

theorem formNorm_le_two_graphNorm (u : closedDomain N) : formNorm N u ≤ 2 * graphNorm N u := by
  have hs : formNorm N u ≤ ‖(u : ScalarL2 N)‖ + ‖closedGradient N u‖ := by
    apply (Real.sqrt_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    dsimp [closedEnergy]
    nlinarith [mul_nonneg (norm_nonneg (u : ScalarL2 N)) (norm_nonneg (closedGradient N u))]
  rw [graphNorm_eq_max]
  calc
    _ ≤ ‖(u : ScalarL2 N)‖ + ‖closedGradient N u‖ := hs
    _ ≤ max ‖(u : ScalarL2 N)‖ ‖closedGradient N u‖ +
        max ‖(u : ScalarL2 N)‖ ‖closedGradient N u‖ :=
      add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = _ := by ring

/-- Cauchy condition for the actual square-root form norm. -/
def FormCauchy (u : ℕ → closedDomain N) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, formNorm N (u m-u n) < ε

/-- The actual closed nonnegative quadratic form is complete in its form norm. -/
theorem formNorm_complete (u : ℕ → closedDomain N) (hu : FormCauchy N u) :
    ∃ v : closedDomain N, Tendsto (fun j => formNorm N (u j-v)) atTop (𝓝 0) := by
  have hs : CauchySeq (fun j => (u j : ScalarL2 N)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hu ε hε
    refine ⟨k,?_⟩
    intro m hm n hn
    rw [dist_eq_norm]
    exact (scalar_norm_le_formNorm N (u m-u n)).trans_lt (hk m hm n hn)
  have hg : CauchySeq (fun j => closedGradient N (u j)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := hu ε hε
    refine ⟨k,?_⟩
    intro m hm n hn
    rw [dist_eq_norm,← map_sub]
    exact (gradient_norm_le_formNorm N (u m-u n)).trans_lt (hk m hm n hn)
  obtain ⟨v,hv,hgv⟩ := closed_form_complete N u hs hg
  refine ⟨v,?_⟩
  have h0 : Tendsto (fun j => ‖(u j : ScalarL2 N)-(v : ScalarL2 N)‖ ^ 2) atTop (𝓝 (0:ℝ)) := by
    have hc : Tendsto (fun _ : ℕ => (v : ScalarL2 N)) atTop (𝓝 (v : ScalarL2 N)) := tendsto_const_nhds
    simpa using (hv.sub hc).norm.pow 2
  have h1 : Tendsto (fun j => ‖closedGradient N (u j)-closedGradient N v‖ ^ 2) atTop (𝓝 (0:ℝ)) := by
    have hc : Tendsto (fun _ : ℕ => closedGradient N v) atTop (𝓝 (closedGradient N v)) := tendsto_const_nhds
    simpa using (hgv.sub hc).norm.pow 2
  have h := (Real.continuous_sqrt.tendsto (0+0)).comp (h0.add h1)
  simp only [formNorm, closedEnergy, map_sub, Submodule.coe_sub]
  change Tendsto ((fun x : ℝ => Real.sqrt x) ∘
    fun j => ‖(u j : ScalarL2 N) - (v : ScalarL2 N)‖ ^ 2 +
      ‖closedGradient N (u j) - closedGradient N v‖ ^ 2) atTop (𝓝 0)
  simpa only [zero_add, Real.sqrt_zero] using h


/-- The graph of the constructed operator is closed in the ORIGINAL L2 product. -/
theorem closedGradient_graph_isClosed :
    IsClosed {p : ScalarL2 N × VectorL2 N | ∃ u : closedDomain N,
      (u : ScalarL2 N) = p.1 ∧ closedGradient N u = p.2} := by
  have he : {p : ScalarL2 N × VectorL2 N | ∃ u : closedDomain N,
      (u : ScalarL2 N) = p.1 ∧ closedGradient N u = p.2} = (closedGraph N : Set _) := by
    apply Set.ext
    intro p
    exact (closedGradient_graph N p).symm
  rw [he]
  exact closedGraph_isClosed N

theorem formNorm_eq_zero_iff (u : closedDomain N) : formNorm N u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply norm_eq_zero.mp
    apply le_antisymm
    · simpa only [h] using scalar_norm_le_formNorm N u
    · exact norm_nonneg _
  · intro h
    subst u
    simp [formNorm,closedEnergy]

end InitialGap.PrincipalClosedGradient20261016
