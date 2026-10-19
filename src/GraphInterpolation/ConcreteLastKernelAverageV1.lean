import GraphInterpolation.ConcreteFiniteAverageV1
import InitialGap.ActualLastKernelDirichletV1

/-!
# Actual original Hilbert/ScalarL2 finite-average constraints of the constructed map

SOURCE_ONLY_NOT_COMPILED. The imported final scalar-average bridge is EXACT
ActualLastKernelDirichletV1 source86eac from continuation005-final-download001.
The graph datum's actual normalized average-zero is transported, not assumed as
an HG or ScalarL2 certificate. No reverse implication or injectivity on arbitrary
central-odd data, Poincare estimate or uniform graph gap is asserted.
-/
namespace GraphInterpolation.ConcreteLastKernelAverageV1
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalSubgroupWeakEigen20261016 InitialGap.PrincipalCongruenceWeakEigen20261016
open InitialGap.Continuation005 Auxiliary.WeakSpectralSmoothing20261016
open GraphInterpolation.ConcreteHGMembershipV1 GraphInterpolation.ConcreteFiniteAverageV1
open scoped MatrixGroups BigOperators
noncomputable section
private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- ScalarL2 deck action is the SAME normalized-data right translation before averaging. -/
theorem scalarDeck_actualHilbert (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))
    (f : OriginalGroup n → ℝ) :
    InitialGap.PrincipalDeckLp20261016.deckLpAction (3 ^ (n + 1)) ℝ ℝ g.out
      (scalarInclusion _ (actualHilbert n Y hY f)) =
        scalarInclusion _ (actualHilbert n Y hY (rightTranslateDatum n (originalReduction n g.out) f)) := by
  rw [← scalarInclusion_quotientDeck, actualHilbert_quotientDeck]

theorem subgroupAverage_actualHilbert (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) :
    subgroupAverage (3 ^ (n + 1)) S (actualHilbert n Y hY f) =
      actualHilbert n Y hY (quotientDatumAverage n S f) :=
  actualHilbert_finiteAverage n Y hY S f

/-- Same original ScalarL2 inclusion and actual finite subgroup, with the SAME normalization. -/
theorem scalarSubgroupAverage_actualHilbert (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) :
    congruenceSubgroupAverage (3 ^ (n + 1)) S (scalarInclusion _ (actualHilbert n Y hY f)) =
      scalarInclusion _ (actualHilbert n Y hY (quotientDatumAverage n S f)) := by
  rw [← scalarInclusion_subgroupAverage, subgroupAverage_actualHilbert]

theorem subgroupAverage_actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) (hf : quotientDatumAverage n S f = 0) :
    subgroupAverage (3 ^ (n + 1)) S (actualHilbert n Y hY f) = 0 := by
  rw [subgroupAverage_actualHilbert, hf, actualHilbert_zero]

theorem scalarSubgroupAverage_actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)))) [Fintype S]
    (f : OriginalGroup n → ℝ) (hf : quotientDatumAverage n S f = 0) :
    congruenceSubgroupAverage (3 ^ (n + 1)) S (scalarInclusion _ (actualHilbert n Y hY f)) = 0 := by
  rw [scalarSubgroupAverage_actualHilbert, hf, actualHilbert_zero, map_zero]

/-- Every genuine principal-congruence image is covered, not only the trivial mean. -/
theorem congruenceAverage_actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (M : ℕ)
    (f : OriginalGroup n → ℝ)
    (hf : quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) M) f = 0) :
    congruenceAverage (3 ^ (n + 1)) M (actualHilbert n Y hY f) = 0 :=
  subgroupAverage_actualHilbert_zero n Y hY _ f hf

theorem scalarCongruenceAverage_actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (M : ℕ)
    (f : OriginalGroup n → ℝ)
    (hf : quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) M) f = 0) :
    congruenceSubgroupAverage (3 ^ (n + 1)) (congruenceImage (3 ^ (n + 1)) M)
      (scalarInclusion _ (actualHilbert n Y hY f)) = 0 :=
  scalarSubgroupAverage_actualHilbert_zero n Y hY _ f hf

/-- The actual last principal-congruence image at the SAME original modulus. -/
theorem last_congruenceAverage_actualHilbert_zero (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ)
    (hf : quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) (3 ^ n)) f = 0) :
    congruenceAverage (3 ^ (n + 1)) (3 ^ n) (actualHilbert n Y hY f) = 0 :=
  congruenceAverage_actualHilbert_zero n Y hY (3 ^ n) f hf

end
end GraphInterpolation.ConcreteLastKernelAverageV1
