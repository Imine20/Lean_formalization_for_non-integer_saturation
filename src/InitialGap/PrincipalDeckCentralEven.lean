import InitialGap.PrincipalDeckHilbert

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace InitialGap.PrincipalDeckCentralEven20261016
open AnalyticDensity20261016 PrincipalDeckMeasure20261016 PrincipalDeckLp20261016
open PrincipalGradientHilbertForm20261016 PrincipalDeckHilbert20261016

/-- The actual central negative identity acts trivially on the ORIGINAL quotient at EVERY level. -/
theorem deckMap_neg_one (N : ℕ) (q : PrincipalSurface N) :
    deckMap N (-1 : IntegralGroup) q = q := by
  induction q using Quotient.inductionOn with
  | h z =>
      change principalProjection N ((-1 : IntegralGroup) • z) = principalProjection N z
      rw [ModularGroup.SL_neg_smul,one_smul]

theorem deckMap_inv_neg_one (N : ℕ) (q : PrincipalSurface N) :
    deckMap N ((-1 : IntegralGroup)⁻¹) q = q := by
  have h := deckMap_mul N ((-1 : IntegralGroup)⁻¹) (-1) q
  rw [inv_mul_cancel,deckMap_one,deckMap_neg_one] at h
  exact h.symm

section Lp
variable (N : ℕ) [NeZero N] (𝕜 E : Type*)
variable [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Central evenness is PROVED for the actual Lp representation, not supplied as an input. -/
theorem deckLpAction_neg_one (u : Lp E 2 (principalBundleMeasure N)) :
    deckLpAction N 𝕜 E (-1) u = u := by
  apply Lp.ext
  filter_upwards [deckLpAction_ae N 𝕜 E (-1) u] with q hq
  simpa only [deckMap_inv_neg_one] using hq

theorem deckLpRepresentation_neg_one : deckLpRepresentation N 𝕜 E (-1) = 1 := by
  apply LinearIsometryEquiv.ext
  intro u
  exact deckLpAction_neg_one N 𝕜 E u

end Lp
section Hilbert
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

theorem hilbertDeck_neg_one (x : HilbertDomain N) : hilbertDeckIsometry N (-1) x = x := by
  apply scalarInclusion_injective N
  rw [scalarInclusion_hilbertDeck,deckLpAction_neg_one]

theorem hilbertDeckRepresentation_neg_one : hilbertDeckRepresentation N (-1) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  exact hilbertDeck_neg_one N x

/-- The actual ambient finite congruence-quotient representation is central-even. -/
theorem quotientHilbertDeckRepresentation_neg_one :
    quotientHilbertDeckRepresentation N (QuotientGroup.mk (-1 : IntegralGroup)) = 1 := by
  rw [quotientHilbertDeckRepresentation_mk]
  exact hilbertDeckRepresentation_neg_one N

end Hilbert
end InitialGap.PrincipalDeckCentralEven20261016
