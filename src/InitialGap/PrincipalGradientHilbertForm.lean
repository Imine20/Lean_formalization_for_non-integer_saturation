import InitialGap.PrincipalClosedGradient
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open MeasureTheory Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalGradientHilbertForm20261016
open AnalyticDensity20261016 PrincipalL2GradientDomain20261016
open PrincipalClosedGradient20261016 PrincipalGradientOperator20261016
open PrincipalInvariantEnergy20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

abbrev HilbertProduct := WithLp 2 (ScalarL2 N × VectorL2 N)

def hilbertGraph : Submodule ℝ (HilbertProduct N) :=
  (closedGraph N).comap (WithLp.linearEquiv 2 ℝ (ScalarL2 N × VectorL2 N)).toLinearMap

abbrev HilbertDomain := hilbertGraph N

theorem hilbertGraph_isClosed : IsClosed (hilbertGraph N : Set (HilbertProduct N)) := by
  exact (closedGraph_isClosed N).preimage
    (show Continuous (WithLp.ofLp : HilbertProduct N → ScalarL2 N × VectorL2 N) from WithLp.prod_continuous_ofLp 2 (ScalarL2 N) (VectorL2 N))

instance hilbertDomain_complete : CompleteSpace (HilbertDomain N) :=
  (hilbertGraph_isClosed N).completeSpace_coe

/-- A genuine Hilbert structure inherited from the L2-product. -/
instance hilbertDomain_inner : InnerProductSpace ℝ (HilbertDomain N) := inferInstance

def hilbertGraphEquiv : HilbertDomain N ≃ₗ[ℝ] closedGraph N where
  toFun x := ⟨WithLp.ofLp x.val,x.property⟩
  invFun x := ⟨WithLp.toLp 2 x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Algebraic identification only: the old domain keeps its ambient scalar norm. -/
def hilbertDomainEquiv : HilbertDomain N ≃ₗ[ℝ] closedDomain N :=
  (hilbertGraphEquiv N).trans (graphDomainEquiv N)

def scalarLinear : HilbertDomain N →ₗ[ℝ] ScalarL2 N where
  toFun x := (WithLp.ofLp x.val).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradientLinear : HilbertDomain N →ₗ[ℝ] VectorL2 N where
  toFun x := (WithLp.ofLp x.val).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalarLinear_bound (x : HilbertDomain N) : ‖scalarLinear N x‖ ≤ 1 * ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x.val
  change ‖x.val.fst‖ ≤ 1 * ‖x.val‖
  nlinarith [norm_nonneg x.val,norm_nonneg x.val.fst,sq_nonneg ‖x.val.snd‖]

theorem gradientLinear_bound (x : HilbertDomain N) : ‖gradientLinear N x‖ ≤ 1 * ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x.val
  change ‖x.val.snd‖ ≤ 1 * ‖x.val‖
  nlinarith [norm_nonneg x.val,norm_nonneg x.val.snd,sq_nonneg ‖x.val.fst‖]

def scalarInclusion : HilbertDomain N →L[ℝ] ScalarL2 N :=
  (scalarLinear N).mkContinuous 1 (scalarLinear_bound N)

def gradientProjection : HilbertDomain N →L[ℝ] VectorL2 N :=
  (gradientLinear N).mkContinuous 1 (gradientLinear_bound N)

theorem scalarInclusion_injective : Function.Injective (scalarInclusion N) := by
  intro x y h
  apply (hilbertGraphEquiv N).injective
  apply firstProjection_injective N
  exact h

theorem scalar_equiv (x : HilbertDomain N) :
    (hilbertDomainEquiv N x : ScalarL2 N) = scalarInclusion N x := rfl

theorem gradient_equiv (x : HilbertDomain N) :
    closedGradient N (hilbertDomainEquiv N x) = gradientProjection N x := by
  change (((graphDomainEquiv N).symm (graphDomainEquiv N (hilbertGraphEquiv N x))).val).2 = _
  rw [(graphDomainEquiv N).symm_apply_apply]
  rfl

theorem norm_eq_formNorm (x : HilbertDomain N) :
    ‖x‖ = formNorm N (hilbertDomainEquiv N x) := by
  change ‖x.val‖ = Real.sqrt (‖scalarInclusion N x‖ ^ 2 +
    ‖closedGradient N (hilbertDomainEquiv N x)‖ ^ 2)
  rw [gradient_equiv]
  exact WithLp.prod_norm_eq_of_L2 x.val

def coreHilbertLift (u : scalarL2Core N) : HilbertDomain N :=
  ⟨WithLp.toLp 2 ((u : ScalarL2 N),l2GradientOperator N u),coreGraph_mem N u⟩

@[simp] theorem scalar_coreHilbertLift (u : scalarL2Core N) :
    scalarInclusion N (coreHilbertLift N u) = (u : ScalarL2 N) := rfl

@[simp] theorem gradient_coreHilbertLift (u : scalarL2Core N) :
    gradientProjection N (coreHilbertLift N u) = l2GradientOperator N u := rfl

theorem scalarInclusion_denseRange : DenseRange (scalarInclusion N) := by
  change Dense (Set.range (scalarInclusion N))
  apply (scalarL2Core_dense N).mono
  intro x hx
  exact ⟨coreHilbertLift N ⟨x,hx⟩,rfl⟩

/-- The actual original core graph is dense for the genuine Hilbert form norm. -/
theorem coreHilbertLift_denseRange : DenseRange (coreHilbertLift N) := by
  rw [DenseRange,Subtype.dense_iff]
  intro x hx
  change WithLp.ofLp x ∈ closure (coreGraph N : Set (ScalarL2 N × VectorL2 N)) at hx
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun j => WithLp.toLp 2 (p j),?_,?_⟩
  · intro j
    obtain ⟨u,hu⟩ := hp j
    refine ⟨coreHilbertLift N u,⟨u,rfl⟩,?_⟩
    exact congrArg (WithLp.toLp 2) hu
  · exact (show Continuous (WithLp.toLp 2 : ScalarL2 N × VectorL2 N → HilbertProduct N)
      from WithLp.prod_continuous_toLp 2 (ScalarL2 N) (VectorL2 N)).tendsto (WithLp.ofLp x) |>.comp hlim

def energyBilinear : LinearMap.BilinForm ℝ (HilbertDomain N) :=
  (innerₗ (VectorL2 N)).compl₁₂ (gradientProjection N).toLinearMap (gradientProjection N).toLinearMap

theorem energyBilinear_continuous :
    Continuous (fun p : HilbertDomain N × HilbertDomain N => energyBilinear N p.1 p.2) :=
  ((gradientProjection N).continuous.comp continuous_fst).inner
    ((gradientProjection N).continuous.comp continuous_snd)

theorem energyBilinear_eq_closed (x y : HilbertDomain N) :
    energyBilinear N x y = closedEnergyBilin N (hilbertDomainEquiv N x) (hilbertDomainEquiv N y) := by
  change inner ℝ (gradientProjection N x) (gradientProjection N y) =
    inner ℝ (closedGradient N (hilbertDomainEquiv N x)) (closedGradient N (hilbertDomainEquiv N y))
  rw [gradient_equiv,gradient_equiv]

theorem inner_eq_scalar_add_energy (x y : HilbertDomain N) :
    inner ℝ x y = inner ℝ (scalarInclusion N x) (scalarInclusion N y) + energyBilinear N x y := rfl

theorem core_energy (f : compactSmoothSpace N) :
    ENNReal.ofReal (energyBilinear N (coreHilbertLift N (scalarCoreEquiv N f))
      (coreHilbertLift N (scalarCoreEquiv N f))) = dirichletEnergy N f f.property.1.differentiable := by
  change ENNReal.ofReal (inner ℝ (l2GradientOperator N (scalarCoreEquiv N f))
    (l2GradientOperator N (scalarCoreEquiv N f))) = _
  rw [real_inner_self_eq_norm_sq,l2GradientOperator_scalarCoreEquiv]
  exact (dirichletEnergy_eq_gradientOperator N (show 3 ≤ N from Fact.out) f).symm

end InitialGap.PrincipalGradientHilbertForm20261016
