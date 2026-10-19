import InitialGap.PrincipalDeckMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace InitialGap.PrincipalDeckLp20261016
open AnalyticDensity20261016 PrincipalDeckMeasure20261016
variable (N : ℕ) [NeZero N] (𝕜 E : Type*)
variable [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Genuine pullback on the ORIGINAL Lp space; inverse action gives the left representation. -/
def deckLpAction (g : IntegralGroup) :
    Lp E 2 (principalBundleMeasure N) →ₗᵢ[𝕜] Lp E 2 (principalBundleMeasure N) :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (deckMap N g⁻¹) (deckMap_measurePreserving N g⁻¹)

theorem deckLpAction_ae (g : IntegralGroup) (u : Lp E 2 (principalBundleMeasure N)) :
    (deckLpAction N 𝕜 E g u : PrincipalSurface N → E) =ᵐ[principalBundleMeasure N]
      (fun q => u (deckMap N g⁻¹ q)) :=
  Lp.coeFn_compMeasurePreserving u (deckMap_measurePreserving N g⁻¹)

theorem deckLpAction_norm (g : IntegralGroup) (u : Lp E 2 (principalBundleMeasure N)) :
    ‖deckLpAction N 𝕜 E g u‖ = ‖u‖ := (deckLpAction N 𝕜 E g).norm_map u

theorem deckLpAction_one (u : Lp E 2 (principalBundleMeasure N)) :
    deckLpAction N 𝕜 E 1 u = u := by
  apply Lp.ext
  filter_upwards [deckLpAction_ae N 𝕜 E 1 u] with q hq
  simpa only [inv_one,deckMap_one] using hq

theorem deckLpAction_mul (g h : IntegralGroup) (u : Lp E 2 (principalBundleMeasure N)) :
    deckLpAction N 𝕜 E (g*h) u = deckLpAction N 𝕜 E g (deckLpAction N 𝕜 E h u) := by
  apply Lp.ext
  have hi := (deckLpAction_ae N 𝕜 E h u).comp_tendsto
    (deckMap_measurePreserving N g⁻¹).quasiMeasurePreserving.tendsto_ae
  filter_upwards [deckLpAction_ae N 𝕜 E (g*h) u,
    deckLpAction_ae N 𝕜 E g (deckLpAction N 𝕜 E h u),hi] with q hl hr hm
  dsimp only [Function.comp_apply] at hm
  rw [hl,hr,hm]
  rw [mul_inv_rev,deckMap_mul]

theorem deckLpAction_surjective (g : IntegralGroup) :
    Function.Surjective (deckLpAction N 𝕜 E g) := by
  intro u
  refine ⟨deckLpAction N 𝕜 E g⁻¹ u,?_⟩
  rw [← deckLpAction_mul N 𝕜 E g g⁻¹ u,mul_inv_cancel,deckLpAction_one]

/-- The actual measure-preserving deck pullback is a linear ISOMETRY EQUIVALENCE. -/
def deckLpEquiv (g : IntegralGroup) :
    Lp E 2 (principalBundleMeasure N) ≃ₗᵢ[𝕜] Lp E 2 (principalBundleMeasure N) :=
  LinearIsometryEquiv.ofSurjective (deckLpAction N 𝕜 E g) (deckLpAction_surjective N 𝕜 E g)

@[simp] theorem deckLpEquiv_apply (g : IntegralGroup) (u : Lp E 2 (principalBundleMeasure N)) :
    deckLpEquiv N 𝕜 E g u = deckLpAction N 𝕜 E g u := rfl

/-- A genuine representation, including its actual multiplication law. -/
def deckLpRepresentation : IntegralGroup →*
    (Lp E 2 (principalBundleMeasure N) ≃ₗᵢ[𝕜] Lp E 2 (principalBundleMeasure N)) where
  toFun := deckLpEquiv N 𝕜 E
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro u
    exact deckLpAction_one N 𝕜 E u
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro u
    exact deckLpAction_mul N 𝕜 E g h u

omit [NeZero N] in
theorem deckMap_gamma (h : CongruenceSubgroup.Gamma N) (q : PrincipalSurface N) :
    deckMap N h.val q = q := by
  induction q using Quotient.inductionOn with
  | h z =>
      change principalProjection N (h • z) = principalProjection N z
      exact principalProjection_smul N h z

/-- The actual congruence kernel acts trivially, preparing finite-quotient factorization. -/
theorem deckLpAction_gamma (h : CongruenceSubgroup.Gamma N)
    (u : Lp E 2 (principalBundleMeasure N)) : deckLpAction N 𝕜 E h.val u = u := by
  apply Lp.ext
  filter_upwards [deckLpAction_ae N 𝕜 E h.val u] with q hq
  have hh : deckMap N h.val⁻¹ q = q := deckMap_gamma N h⁻¹ q
  simpa only [hh] using hq

end InitialGap.PrincipalDeckLp20261016
