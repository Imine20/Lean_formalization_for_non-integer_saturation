import GraphInterpolation.CongruenceCandidate
import GraphInterpolation.CuspSeparation
import ConductorTower20261016.Reduction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Concrete first lemmas for the original five-letter geometric transfer

SOURCE_NOT_COMPILED: this source has complete proof terms but has not been
elaborated or compiled in this preparation. It reuses existing integral
surjectivity and the actual nonparabolic height bound. It does not prove a
cutoff construction, a graph-to-HG transfer, or a uniform spectral gap.
The group and modulus are the original full SL2 realization.
-/

namespace GraphInterpolation.ConcreteFirstLemmasV2

open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups

noncomputable section

local instance originalModulusNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) :=
  ⟨by positivity⟩

local instance originalGammaNormal (n : ℕ) :
    (CongruenceSubgroup.Gamma (3 ^ (n + 1))).Normal :=
  CongruenceSubgroup.Gamma_normal _

local instance originalQuotientFintype (n : ℕ) :
    Fintype (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) :=
  Fintype.ofFinite _

/-- The original reduction is surjective, using the already proved level n+1 lift. -/
theorem originalReduction_surjective (n : ℕ) :
    Function.Surjective (originalReduction n) := by
  intro g
  exact ConductorTower20261016.integral_lift (n + 1) g

/-- The surface's original Gamma subgroup is literally this reduction kernel. -/
theorem originalGamma_eq_kernel (n : ℕ) :
    CongruenceSubgroup.Gamma (3 ^ (n + 1)) = (originalReduction n).ker := by
  rfl

/-- First isomorphism for the FULL ambient integral quotient, not Gamma(3)/Gamma(N). -/
def originalQuotientEquiv (n : ℕ) :
    (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) ≃* OriginalGroup n :=
  QuotientGroup.quotientKerEquivOfSurjective (originalReduction n)
    (originalReduction_surjective n)

@[simp] theorem originalQuotientEquiv_mk (n : ℕ) (A : IntegralGroup) :
    originalQuotientEquiv n (QuotientGroup.mk A) = originalReduction n A := by
  rfl

/-- Actual full ambient index/cardinality equality without an assumed index formula. -/
theorem originalQuotient_nat_card (n : ℕ) :
    Nat.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) =
      Nat.card (OriginalGroup n) := by
  exact Nat.card_congr (originalQuotientEquiv n).toEquiv

/-- The same equality for the concrete finite enumerations used in the bundle measure. -/
theorem originalQuotient_fintype_card (n : ℕ) :
    Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) =
      Fintype.card (OriginalGroup n) := by
  exact Fintype.card_congr (originalQuotientEquiv n).toEquiv

/-- A genuine nonparabolic translate of a point above height2 misses the seed's lower strip. -/
theorem nonparabolic_above_two_height_lt_three_quarters
    (g : IntegralGroup) (z : ℍ) (hz : 2 < z.im) (hc : g 1 0 ≠ 0) :
    (g • z).im < (3 / 4 : ℝ) := by
  have hinv : 1 / z.im < (3 / 4 : ℝ) :=
    (div_lt_iff₀ z.im_pos).mpr (by nlinarith)
  exact lt_of_le_of_lt (GraphInterpolation.nonparabolic_height_le g hc z) hinv

end
end GraphInterpolation.ConcreteFirstLemmasV2
