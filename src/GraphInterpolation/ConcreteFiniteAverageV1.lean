import GraphInterpolation.ConcreteLinearityV1
import GraphInterpolation.ConcreteHGMembershipV1
import GraphInterpolation.ConcreteEquivarianceV1
import InitialGap.PrincipalDeckAverage

/-!
# The actual constructed HG map intertwines every finite quotient-subgroup average

SOURCE_ONLY_NOT_COMPILED. The map is the unchanged wider-seed/ratio candidate in
the ORIGINAL compact smooth core and Hilbert form domain. Linearity is derived
from the actual finite-support orbit sums. The inverse deck action gives RIGHT
translation of the finite datum, and both averages use exactly 1/card(S).
Only a graph-datum average-zero hypothesis is used in the zero-constraint
corollary. No L2, equivariance, linearity or HG-average certificate is an input.
-/
namespace GraphInterpolation.ConcreteFiniteAverageV1
open Set UpperHalfPlane MeasureTheory
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalDeckEnergy20261016
open InitialGap.PrincipalDeckCore20261016 InitialGap.PrincipalDeckHilbert20261016
open InitialGap.PrincipalGradientOperator20261016 InitialGap.PrincipalGradientHilbertForm20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteHGMembershipV1 GraphInterpolation.ConcreteLinearityV1
open GraphInterpolation.ConcreteEquivarianceV1
open scoped MatrixGroups BigOperators
noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- Right multiplication is forced by the original INVERSE deck convention. -/
def rightTranslateDatum (n : ℕ) (a : OriginalGroup n) (f : OriginalGroup n → ℝ) :
    OriginalGroup n → ℝ := fun x => f (x * a)

/-- Actual compact-smooth linearity, with both domain conditions already proved. -/
def actualCompactSmoothLinearMap (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) :
    (OriginalGroup n → ℝ) →ₗ[ℝ] compactSmoothSpace (3 ^ (n + 1)) where
  toFun := actualCompactSmooth n Y hY
  map_add' f h := by
    apply Subtype.ext
    exact cutoffGraphCandidate_add n (rhoY (2 * Y)) (ratioY Y)
      (rhoY_hasCompactSupport (2 * Y) (by linarith)) (ratioY_invariant Y) f h
  map_smul' c f := by
    apply Subtype.ext
    exact cutoffGraphCandidate_smul n (rhoY (2 * Y)) (ratioY Y) (ratioY_invariant Y) c f

/-- The concrete Hilbert lift is linear; original scalar inclusion proves the identity. -/
def actualHilbertLinearMap (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) :
    (OriginalGroup n → ℝ) →ₗ[ℝ] HilbertDomain (3 ^ (n + 1)) where
  toFun := actualHilbert n Y hY
  map_add' f h := by
    apply scalarInclusion_injective (3 ^ (n + 1))
    simp only [map_add, actualHilbert_scalar]
    exact ((scalarOperator (3 ^ (n + 1))).comp (actualCompactSmoothLinearMap n Y hY)).map_add f h
  map_smul' c f := by
    apply scalarInclusion_injective (3 ^ (n + 1))
    simp only [map_smul, actualHilbert_scalar]
    exact ((scalarOperator (3 ^ (n + 1))).comp (actualCompactSmoothLinearMap n Y hY)).map_smul c f

@[simp] theorem actualHilbertLinearMap_apply (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) : actualHilbertLinearMap n Y hY f = actualHilbert n Y hY f := rfl

@[simp] theorem actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) :
    actualHilbert n Y hY 0 = 0 := (actualHilbertLinearMap n Y hY).map_zero

/-- Exact inverse-deck equivariance in the ORIGINAL compact smooth core. -/
theorem actualCompactSmooth_deckCore (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (A : IntegralGroup) (f : OriginalGroup n → ℝ) :
    deckCore (3 ^ (n + 1)) A (actualCompactSmooth n Y hY f) =
      actualCompactSmooth n Y hY (rightTranslateDatum n (originalReduction n A) f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  change cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f (A⁻¹ • z) =
    cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) (fun x => f (x * originalReduction n A)) z
  exact cutoffGraphLift_inverse_action n (rhoY (2 * Y)) (ratioY Y) f (ratioY_invariant Y) A z

/-- Original Hilbert action, original scalar L2 action, SAME concrete candidate. -/
theorem actualHilbert_integralDeck (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (A : IntegralGroup) (f : OriginalGroup n → ℝ) :
    hilbertDeckIsometry (3 ^ (n + 1)) A (actualHilbert n Y hY f) =
      actualHilbert n Y hY (rightTranslateDatum n (originalReduction n A) f) := by
  apply scalarInclusion_injective (3 ^ (n + 1))
  simp only [scalarInclusion_hilbertDeck, actualHilbert_scalar]
  rw [← scalarOperator_deckCore, actualCompactSmooth_deckCore]

/-- Chosen representatives are exactly those used by the actual quotient action. -/
theorem actualHilbert_quotientDeck (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))
    (f : OriginalGroup n → ℝ) :
    quotientHilbertDeckRepresentation (3 ^ (n + 1)) g (actualHilbert n Y hY f) =
      actualHilbert n Y hY (rightTranslateDatum n (originalReduction n g.out) f) := by
  have hg : (QuotientGroup.mk g.out : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) = g :=
    Quotient.out_eq g
  calc
    _ = quotientHilbertDeckRepresentation (3 ^ (n + 1)) (QuotientGroup.mk g.out)
        (actualHilbert n Y hY f) :=
      (congrArg (fun a => quotientHilbertDeckRepresentation (3 ^ (n + 1)) a
        (actualHilbert n Y hY f)) hg).symm
    _ = _ := actualHilbert_integralDeck n Y hY g.out f

/-- All elements of ANY actual finite quotient subgroup, normalized by its true cardinality. -/
def quotientDatumAverage (n : ℕ)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) : OriginalGroup n → ℝ :=
  (Fintype.card S : ℝ)⁻¹ • ∑ g : S, rightTranslateDatum n (originalReduction n g.val.out) f

@[simp] theorem quotientDatumAverage_apply (n : ℕ)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) (x : OriginalGroup n) :
    quotientDatumAverage n S f x =
      (Fintype.card S : ℝ)⁻¹ * ∑ g : S, f (x * originalReduction n g.val.out) := by
  simp [quotientDatumAverage, rightTranslateDatum, Finset.sum_apply]

/-- Finite averages commute with the actual constructed map, BEFORE any zero assumption. -/
theorem actualHilbert_finiteAverage (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) :
    Auxiliary.FiniteHilbertAverage20261016.average
      ((quotientHilbertDeckRepresentation (3 ^ (n + 1))).comp S.subtype) (actualHilbert n Y hY f) =
        actualHilbert n Y hY (quotientDatumAverage n S f) := by
  classical
  rw [Auxiliary.FiniteHilbertAverage20261016.average_apply]
  calc
    _ = (Fintype.card S : ℝ)⁻¹ • ∑ g : S,
        actualHilbert n Y hY (rightTranslateDatum n (originalReduction n g.val.out) f) := by
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      exact actualHilbert_quotientDeck n Y hY g.val f
    _ = _ := by
      change (Fintype.card S : ℝ)⁻¹ • ∑ g : S,
        actualHilbertLinearMap n Y hY (rightTranslateDatum n (originalReduction n g.val.out) f) =
          actualHilbertLinearMap n Y hY ((Fintype.card S : ℝ)⁻¹ •
            ∑ g : S, rightTranslateDatum n (originalReduction n g.val.out) f)
      rw [map_smul, map_sum]

/-- The ONLY supplied constraint is zero average of the actual finite graph datum. -/
theorem actualHilbert_finiteAverage_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) (hf : quotientDatumAverage n S f = 0) :
    Auxiliary.FiniteHilbertAverage20261016.average
      ((quotientHilbertDeckRepresentation (3 ^ (n + 1))).comp S.subtype) (actualHilbert n Y hY f) = 0 := by
  rw [actualHilbert_finiteAverage, hf, actualHilbert_zero]

end
end GraphInterpolation.ConcreteFiniteAverageV1
