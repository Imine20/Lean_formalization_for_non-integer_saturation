import Auxiliary.WeakSpectralSmoothing20261016.GlobalL2V6
import InitialGap.PrincipalDeckLp

noncomputable section
open MeasureTheory UpperHalfPlane
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016
open InitialGap.PrincipalDeckMeasure20261016 InitialGap.PrincipalDeckLp20261016

/-- Measurable equivalence of the actual canonical quotient. -/
def kernelDeckEquiv (N : ℕ) (g : IntegralGroup) : PrincipalSurface N ≃ᵐ PrincipalSurface N where
  toFun := deckMap N g
  invFun := deckMap N g⁻¹
  left_inv q := by rw [← deckMap_mul, inv_mul_cancel, deckMap_one]
  right_inv q := by rw [← deckMap_mul, mul_inv_cancel, deckMap_one]
  measurable_toFun := deckMap_measurable N g
  measurable_invFun := deckMap_measurable N g⁻¹

lemma kernelRow_ambient (N : ℕ) (R : ℝ) (g : IntegralGroup) (q r : PrincipalSurface N) :
    kernelRow N R (deckMap N g q) (deckMap N g r) = kernelRow N R q r :=
  congrArg ENNReal.toReal (normalizedQuotientKernel_ambient N R g q r)

lemma pointwiseRegularizer_deck (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (g : IntegralGroup) (f : ScalarL2 N) (q : PrincipalSurface N) :
    pointwiseRegularizer N hR (deckLpAction N ℝ ℝ g f) q =
      pointwiseRegularizer N hR f (deckMap N g⁻¹ q) := by
  rw [pointwiseRegularizer_integral, pointwiseRegularizer_integral]
  calc
    _ = ∫ r, kernelRow N R q r * f (deckMap N g⁻¹ r) ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [deckLpAction_ae N ℝ ℝ g f] with r hr
      rw [hr]
    _ = ∫ r, kernelRow N R q (deckMap N g r) * f r ∂principalBundleMeasure N := by
      rw [← (deckMap_measurePreserving N g).integral_comp
        (kernelDeckEquiv N g).measurableEmbedding]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by
        dsimp only
        rw [← deckMap_mul, inv_mul_cancel, deckMap_one])
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by
        dsimp only
        have hh := kernelRow_ambient N R g (deckMap N g⁻¹ q) r
        rw [← deckMap_mul, mul_inv_cancel, deckMap_one] at hh
        rw [hh])

lemma regularizer_deck (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (g : IntegralGroup) (f : ScalarL2 N) :
    regularizer N hR (deckLpAction N ℝ ℝ g f) =
      deckLpAction N ℝ ℝ g (regularizer N hR f) := by
  apply Lp.ext
  have hi := (pointwiseRegularizer_memLp N hR f).coeFn_toLp.comp_tendsto
    (deckMap_measurePreserving N g⁻¹).quasiMeasurePreserving.tendsto_ae
  filter_upwards [(pointwiseRegularizer_memLp N hR (deckLpAction N ℝ ℝ g f)).coeFn_toLp,
    deckLpAction_ae N ℝ ℝ g (regularizer N hR f), hi] with q hl hr hm
  change regularizer N hR (deckLpAction N ℝ ℝ g f) q = _ at hl
  change regularizer N hR f (deckMap N g⁻¹ q) = _ at hm
  rw [hl, hr, hm]
  exact pointwiseRegularizer_deck N hR g f q

/-- Normalized averages of actual ambient deck operators. -/
def finiteDeckAverage (N : ℕ) [NeZero N] (s : Finset IntegralGroup) (f : ScalarL2 N) : ScalarL2 N :=
  (s.card : ℝ)⁻¹ • ∑ g ∈ s, deckLpAction N ℝ ℝ g f

lemma regularizer_finiteDeckAverage (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (s : Finset IntegralGroup) (f : ScalarL2 N) :
    regularizer N hR (finiteDeckAverage N s f) = finiteDeckAverage N s (regularizer N hR f) := by
  simp only [finiteDeckAverage, map_smul, map_sum, regularizer_deck]

lemma regularizer_finiteDeckAverage_zero (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (s : Finset IntegralGroup) (f : ScalarL2 N) (hf : finiteDeckAverage N s f = 0) :
    finiteDeckAverage N s (regularizer N hR f) = 0 := by
  rw [← regularizer_finiteDeckAverage, hf, map_zero]

local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- The natural average over an actual finite subgroup of the actual congruence quotient. -/
def congruenceSubgroupAverage (N : ℕ) [NeZero N]
    (K : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)) [Fintype K]
    (f : ScalarL2 N) : ScalarL2 N :=
  (Fintype.card K : ℝ)⁻¹ • ∑ g : K, deckLpAction N ℝ ℝ g.val.out f

lemma regularizer_congruenceSubgroupAverage (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (K : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)) [Fintype K]
    (f : ScalarL2 N) :
    regularizer N hR (congruenceSubgroupAverage N K f) =
      congruenceSubgroupAverage N K (regularizer N hR f) := by
  simp only [congruenceSubgroupAverage, map_smul, map_sum, regularizer_deck]

lemma regularizer_congruenceSubgroupAverage_zero (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (K : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)) [Fintype K]
    (f : ScalarL2 N) (hf : congruenceSubgroupAverage N K f = 0) :
    congruenceSubgroupAverage N K (regularizer N hR f) = 0 := by
  rw [← regularizer_congruenceSubgroupAverage, hf, map_zero]

#print axioms regularizer_deck
#print axioms regularizer_finiteDeckAverage_zero
#print axioms regularizer_congruenceSubgroupAverage_zero
end Auxiliary.WeakSpectralSmoothing20261016
