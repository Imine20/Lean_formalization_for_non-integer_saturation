import InitialGap.PrincipalDeckCore
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option maxHeartbeats 2000000

noncomputable section
open MeasureTheory Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalDeckHilbert20261016
open AnalyticDensity20261016 PrincipalDeckMeasure20261016 PrincipalDeckLp20261016
open PrincipalDeckCore20261016 PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- The actual dense graph-core embedding is linear. -/
def coreHilbertLinear : scalarL2Core N →ₗ[ℝ] HilbertDomain N where
  toFun := coreHilbertLift N
  map_add' u v := by
    apply scalarInclusion_injective N
    simp only [map_add,scalar_coreHilbertLift,Submodule.coe_add]
  map_smul' c u := by
    apply scalarInclusion_injective N
    simp only [map_smul,scalar_coreHilbertLift,Submodule.coe_smul,RingHom.id_apply]

theorem coreHilbertLinear_injective : Function.Injective (coreHilbertLinear N) := by
  intro u v h
  apply Subtype.ext
  simpa only [coreHilbertLinear,LinearMap.coe_mk,AddHom.coe_mk,scalar_coreHilbertLift] using
    congrArg (scalarInclusion N) h

def hilbertCore : Submodule ℝ (HilbertDomain N) := LinearMap.range (coreHilbertLinear N)

def smoothCoreEquiv : compactSmoothSpace N ≃ₗ[ℝ] hilbertCore N :=
  (scalarCoreEquiv N).trans (LinearEquiv.ofInjective (coreHilbertLinear N) (coreHilbertLinear_injective N))

@[simp] theorem smoothCoreEquiv_coe (f : compactSmoothSpace N) :
    (smoothCoreEquiv N f : HilbertDomain N) = coreHilbertLift N (scalarCoreEquiv N f) := rfl

theorem hilbertCore_subtype_dense : DenseRange ((hilbertCore N).subtypeL) := by
  change Dense (Set.range ((↑) : hilbertCore N → HilbertDomain N))
  apply (coreHilbertLift_denseRange N).mono
  rintro x ⟨u,rfl⟩
  exact ⟨⟨coreHilbertLift N u,⟨u,rfl⟩⟩,rfl⟩

def coreDeckLinear (g : IntegralGroup) : hilbertCore N →ₗ[ℝ] hilbertCore N :=
  (smoothCoreEquiv N).toLinearMap.comp ((deckCore N g).comp (smoothCoreEquiv N).symm.toLinearMap)

@[simp] theorem coreDeckLinear_apply (g : IntegralGroup) (u : hilbertCore N) :
    coreDeckLinear N g u = smoothCoreEquiv N (deckCore N g ((smoothCoreEquiv N).symm u)) := rfl

theorem smoothCoreEquiv_norm (f : compactSmoothSpace N) :
    ‖smoothCoreEquiv N f‖ = ‖coreHilbertLift N (scalarCoreEquiv N f)‖ := rfl

theorem coreDeckLinear_norm (g : IntegralGroup) (u : hilbertCore N) :
    ‖coreDeckLinear N g u‖ = ‖u‖ := by
  calc
    _ = ‖smoothCoreEquiv N (deckCore N g ((smoothCoreEquiv N).symm u))‖ :=
      congrArg norm (coreDeckLinear_apply N g u)
    _ = ‖coreHilbertLift N (scalarCoreEquiv N (deckCore N g ((smoothCoreEquiv N).symm u)))‖ :=
      smoothCoreEquiv_norm N _
    _ = ‖coreHilbertLift N (scalarCoreEquiv N ((smoothCoreEquiv N).symm u))‖ :=
      coreHilbertLift_deckCore_norm N g ((smoothCoreEquiv N).symm u)
    _ = ‖smoothCoreEquiv N ((smoothCoreEquiv N).symm u)‖ := (smoothCoreEquiv_norm N _).symm
    _ = ‖u‖ := congrArg norm ((smoothCoreEquiv N).apply_symm_apply u)

/-- Actual core norm preservation provides the isometry to be extended. -/
def coreDeckIsometry (g : IntegralGroup) : hilbertCore N →ₗᵢ[ℝ] HilbertDomain N where
  toLinearMap := (hilbertCore N).subtype.comp (coreDeckLinear N g)
  norm_map' := coreDeckLinear_norm N g

/-- Extend only the proved actual dense-core isometry into the proved COMPLETE form domain. -/
def hilbertDeckLinear (g : IntegralGroup) : HilbertDomain N →L[ℝ] HilbertDomain N :=
  (coreDeckIsometry N g).toContinuousLinearMap.extend (hilbertCore N).subtypeL

@[simp] theorem hilbertDeckLinear_core (g : IntegralGroup) (f : compactSmoothSpace N) :
    hilbertDeckLinear N g (coreHilbertLift N (scalarCoreEquiv N f)) =
      coreHilbertLift N (scalarCoreEquiv N (deckCore N g f)) := by
  rw [← smoothCoreEquiv_coe,← smoothCoreEquiv_coe]
  change hilbertDeckLinear N g ((hilbertCore N).subtypeL (smoothCoreEquiv N f)) = _
  rw [hilbertDeckLinear,
    ContinuousLinearMap.extend_eq _ (hilbertCore_subtype_dense N)
      isometry_subtype_coe.isUniformInducing]
  change (coreDeckLinear N g (smoothCoreEquiv N f) : HilbertDomain N) = _
  exact congrArg (fun u : hilbertCore N => (u : HilbertDomain N))
    ((coreDeckLinear_apply N g (smoothCoreEquiv N f)).trans
      (congrArg (fun h : compactSmoothSpace N => smoothCoreEquiv N (deckCore N g h))
        ((smoothCoreEquiv N).symm_apply_apply f)))

theorem hilbertDeckLinear_norm (g : IntegralGroup) (x : HilbertDomain N) :
    ‖hilbertDeckLinear N g x‖ = ‖x‖ := by
  refine (hilbertCore_subtype_dense N).induction_on
    (p := fun x => ‖hilbertDeckLinear N g x‖ = ‖x‖) x ?_ ?_
  · exact isClosed_eq (hilbertDeckLinear N g).continuous.norm continuous_norm
  intro u
  rw [hilbertDeckLinear,
    ContinuousLinearMap.extend_eq _ (hilbertCore_subtype_dense N)
      isometry_subtype_coe.isUniformInducing]
  exact (coreDeckIsometry N g).norm_map u

def hilbertDeckIsometry (g : IntegralGroup) : HilbertDomain N →ₗᵢ[ℝ] HilbertDomain N where
  toLinearMap := (hilbertDeckLinear N g).toLinearMap
  norm_map' := hilbertDeckLinear_norm N g

/-- The completed action intertwines with the ORIGINAL scalar Lp deck pullback. -/
theorem scalarInclusion_hilbertDeck (g : IntegralGroup) (x : HilbertDomain N) :
    scalarInclusion N (hilbertDeckIsometry N g x) =
      deckLpAction N ℝ ℝ g (scalarInclusion N x) := by
  change scalarInclusion N (hilbertDeckLinear N g x) = _
  refine (coreHilbertLift_denseRange N).induction_on
    (p := fun x => scalarInclusion N (hilbertDeckLinear N g x) =
      deckLpAction N ℝ ℝ g (scalarInclusion N x)) x ?_ ?_
  · exact isClosed_eq ((scalarInclusion N).continuous.comp (hilbertDeckLinear N g).continuous)
      ((deckLpAction N ℝ ℝ g).continuous.comp (scalarInclusion N).continuous)
  intro u
  obtain ⟨f,rfl⟩ := (scalarCoreEquiv N).surjective u
  rw [hilbertDeckLinear_core,scalar_coreHilbertLift,scalar_coreHilbertLift]
  exact scalarOperator_deckCore N g f

theorem hilbertDeck_one (x : HilbertDomain N) : hilbertDeckIsometry N 1 x = x := by
  apply scalarInclusion_injective N
  rw [scalarInclusion_hilbertDeck,deckLpAction_one]

theorem hilbertDeck_mul (g h : IntegralGroup) (x : HilbertDomain N) :
    hilbertDeckIsometry N (g*h) x = hilbertDeckIsometry N g (hilbertDeckIsometry N h x) := by
  apply scalarInclusion_injective N
  rw [scalarInclusion_hilbertDeck,scalarInclusion_hilbertDeck,scalarInclusion_hilbertDeck,
    deckLpAction_mul]

theorem hilbertDeck_surjective (g : IntegralGroup) : Function.Surjective (hilbertDeckIsometry N g) := by
  intro x
  refine ⟨hilbertDeckIsometry N g⁻¹ x,?_⟩
  rw [← hilbertDeck_mul,mul_inv_cancel,hilbertDeck_one]

def hilbertDeckEquiv (g : IntegralGroup) : HilbertDomain N ≃ₗᵢ[ℝ] HilbertDomain N :=
  LinearIsometryEquiv.ofSurjective (hilbertDeckIsometry N g) (hilbertDeck_surjective N g)

@[simp] theorem hilbertDeckEquiv_apply (g : IntegralGroup) (x : HilbertDomain N) :
    hilbertDeckEquiv N g x = hilbertDeckIsometry N g x := rfl

/-- The actual closed gradient form is invariant on ALL of its genuine Hilbert domain. -/
theorem hilbertDeck_energyBilinear (g : IntegralGroup) (x y : HilbertDomain N) :
    energyBilinear N (hilbertDeckIsometry N g x) (hilbertDeckIsometry N g y) =
      energyBilinear N x y := by
  have hH := (hilbertDeckIsometry N g).inner_map_map x y
  have hL := (deckLpAction N ℝ ℝ g).inner_map_map (scalarInclusion N x) (scalarInclusion N y)
  rw [inner_eq_scalar_add_energy,inner_eq_scalar_add_energy,
    scalarInclusion_hilbertDeck,scalarInclusion_hilbertDeck] at hH
  linarith

def hilbertDeckRepresentation : IntegralGroup →* (HilbertDomain N ≃ₗᵢ[ℝ] HilbertDomain N) where
  toFun := hilbertDeckEquiv N
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    exact hilbertDeck_one N x
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    exact hilbertDeck_mul N g h x

theorem hilbertDeck_gamma (h : CongruenceSubgroup.Gamma N) (x : HilbertDomain N) :
    hilbertDeckIsometry N h.val x = x := by
  apply scalarInclusion_injective N
  rw [scalarInclusion_hilbertDeck,deckLpAction_gamma]

local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N

theorem congruence_le_hilbertDeck_kernel :
    CongruenceSubgroup.Gamma N ≤ (hilbertDeckRepresentation N).ker := by
  intro g hg
  change hilbertDeckEquiv N g = 1
  apply LinearIsometryEquiv.ext
  intro x
  exact hilbertDeck_gamma N ⟨g,hg⟩ x

/-- The SAME original finite congruence quotient acts on the SAME completed form domain. -/
def quotientHilbertDeckRepresentation : (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) →*
    (HilbertDomain N ≃ₗᵢ[ℝ] HilbertDomain N) :=
  QuotientGroup.lift (CongruenceSubgroup.Gamma N) (hilbertDeckRepresentation N)
    (congruence_le_hilbertDeck_kernel N)

@[simp] theorem quotientHilbertDeckRepresentation_mk (g : IntegralGroup) :
    quotientHilbertDeckRepresentation N (QuotientGroup.mk g) = hilbertDeckEquiv N g := rfl

end InitialGap.PrincipalDeckHilbert20261016
