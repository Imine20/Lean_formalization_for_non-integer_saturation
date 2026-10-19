import InitialGap.PrincipalDeckEnergy
import InitialGap.PrincipalDeckLp
import InitialGap.PrincipalGradientHilbertForm

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ENNReal
namespace InitialGap.PrincipalDeckCore20261016
open AnalyticDensity20261016 PrincipalDeckMeasure20261016 PrincipalDeckLp20261016
open PrincipalDeckEnergy20261016 PrincipalLocalHomeomorphism20261016 PrincipalProperAction20261016
open PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalGradientHilbertForm20261016 PrincipalClosedGradient20261016

/-- Continuity of the actual deck map follows from the actual quotient topology. -/
theorem deckMap_continuous (N : ℕ) (g : IntegralGroup) : Continuous (deckMap N g) := by
  apply (principalProjection_openQuotient N).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : ℍ => principalProjection N (g • z))
  exact (principalProjection_openQuotient N).continuous.comp (integral_action_continuous g)

/-- The actual deck action is a homeomorphism on the ORIGINAL quotient. -/
def deckHomeomorph (N : ℕ) (g : IntegralGroup) : PrincipalSurface N ≃ₜ PrincipalSurface N where
  toFun := deckMap N g
  invFun := deckMap N g⁻¹
  left_inv q := by rw [← deckMap_mul,inv_mul_cancel,deckMap_one]
  right_inv q := by rw [← deckMap_mul,mul_inv_cancel,deckMap_one]
  continuous_toFun := deckMap_continuous N g
  continuous_invFun := deckMap_continuous N g⁻¹

theorem deckScalar_hasCompactSupport (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (deckScalar N g f) :=
  hf.comp_homeomorph (deckHomeomorph N g⁻¹)

/-- Actual linear action on the SAME compact smooth scalar core. -/
def deckCore (N : ℕ) (g : IntegralGroup) : compactSmoothSpace N →ₗ[ℝ] compactSmoothSpace N where
  toFun f := ⟨deckScalar N g f, deckScalar_smooth N g f f.property.1,
    deckScalar_hasCompactSupport N g f f.property.2⟩
  map_add' f h := by apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; rfl

@[simp] theorem deckCore_apply (N : ℕ) (g : IntegralGroup)
    (f : compactSmoothSpace N) (q : PrincipalSurface N) :
    (deckCore N g f).val q = f.val (deckMap N g⁻¹ q) := rfl

theorem deckCore_one (N : ℕ) (f : compactSmoothSpace N) : deckCore N 1 f = f := by
  apply Subtype.ext
  funext q
  change f.val (deckMap N 1⁻¹ q) = f.val q
  rw [inv_one,deckMap_one]

theorem deckCore_mul (N : ℕ) (g h : IntegralGroup) (f : compactSmoothSpace N) :
    deckCore N (g*h) f = deckCore N g (deckCore N h f) := by
  apply Subtype.ext
  funext q
  change f.val (deckMap N (g*h)⁻¹ q) = f.val (deckMap N h⁻¹ (deckMap N g⁻¹ q))
  rw [mul_inv_rev,deckMap_mul]

/-- Scalar embedding intertwines the ACTUAL core and ACTUAL Lp actions. -/
theorem scalarOperator_deckCore (N : ℕ) [NeZero N] (g : IntegralGroup)
    (f : compactSmoothSpace N) :
    scalarOperator N (deckCore N g f) = deckLpAction N ℝ ℝ g (scalarOperator N f) := by
  apply Lp.ext
  have hi := (scalarOperator_ae N f).comp_tendsto
    (deckMap_measurePreserving N g⁻¹).quasiMeasurePreserving.tendsto_ae
  filter_upwards [scalarOperator_ae N (deckCore N g f),
    deckLpAction_ae N ℝ ℝ g (scalarOperator N f),hi] with q hl hr hm
  dsimp only [Function.comp_apply] at hm
  rw [hl,hr,hm]
  rfl

theorem scalarOperator_deckCore_norm (N : ℕ) [NeZero N] (g : IntegralGroup)
    (f : compactSmoothSpace N) : ‖scalarOperator N (deckCore N g f)‖ = ‖scalarOperator N f‖ := by
  rw [scalarOperator_deckCore,deckLpAction_norm]

/-- The genuine gradient norm is preserved, by actual geometric energy equality. -/
theorem gradientOperator_deckCore_norm_sq (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (g : IntegralGroup) (f : compactSmoothSpace N) :
    ‖gradientOperator N hN (deckCore N g f)‖ ^ 2 = ‖gradientOperator N hN f‖ ^ 2 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  calc
    _ = dirichletEnergy N (deckCore N g f) (deckCore N g f).property.1.differentiable :=
      (dirichletEnergy_eq_gradientOperator N hN (deckCore N g f)).symm
    _ = dirichletEnergy N f f.property.1.differentiable :=
      deckScalar_dirichletEnergy N g f f.property.1
    _ = _ := dirichletEnergy_eq_gradientOperator N hN f

/-- The actual Hilbert form norm of a core function, in the genuine WithLp2 product. -/
theorem coreHilbertLift_norm_sq (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (f : compactSmoothSpace N) :
    ‖coreHilbertLift N (scalarCoreEquiv N f)‖ ^ 2 =
      ‖scalarOperator N f‖ ^ 2 + ‖gradientOperator N (show 3 ≤ N from Fact.out) f‖ ^ 2 := by
  change ‖WithLp.toLp 2 ((scalarCoreEquiv N f : ScalarL2 N),
    l2GradientOperator N (scalarCoreEquiv N f))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖scalarOperator N f‖ ^ 2 + ‖l2GradientOperator N (scalarCoreEquiv N f)‖ ^ 2 = _
  rw [l2GradientOperator_scalarCoreEquiv]

/-- Actual deck pullback preserves the genuine Hilbert form norm on the actual dense core. -/
theorem coreHilbertLift_deckCore_norm (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (g : IntegralGroup) (f : compactSmoothSpace N) :
    ‖coreHilbertLift N (scalarCoreEquiv N (deckCore N g f))‖ =
      ‖coreHilbertLift N (scalarCoreEquiv N f)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coreHilbertLift_norm_sq,coreHilbertLift_norm_sq,
    scalarOperator_deckCore_norm,gradientOperator_deckCore_norm_sq]

end InitialGap.PrincipalDeckCore20261016
