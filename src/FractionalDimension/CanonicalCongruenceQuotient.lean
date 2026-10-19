import FractionalDimension.CongruenceDigits
import FractionalDimension.PrimePowerSL2Lift
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Canonical realization of the exact integer congruence quotient

GammaThree is the kernel of SL2(Z)->SL2(ZMod3), and GammaHigh u is the
kernel of reduction modulo 3^(u+1). The subgroup GammaInside u is its
restriction to GammaThree. The actual first-isomorphism equivalence below
identifies GammaThree/GammaInside u with the genuine finite principal kernel.
Surjectivity is proved by explicit integral elementary-matrix lifts.
-/

namespace FractionalDimension.CanonicalCongruenceQuotient

open CongruenceTower

/-- The exact principal integer congruence subgroup Gamma(3^(u+1)). -/
def GammaHigh (u : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (integerReduction u).ker

instance gammaHigh_normal (u : ℕ) : (GammaHigh u).Normal :=
  (integerReduction u).normal_ker

/-- Regard Gamma(3^(u+1)) inside Gamma(3), as required for the quotient. -/
def GammaInside (u : ℕ) : Subgroup GammaThree := (GammaHigh u).subgroupOf GammaThree

instance gammaInside_normal (u : ℕ) : (GammaInside u).Normal := Subgroup.normal_subgroupOf

/-- The canonical reduction has precisely the advertised high-level kernel. -/
theorem fromGammaThree_kernel (u : ℕ) : (fromGammaThree u).ker = GammaInside u := by
  ext A
  change fromGammaThree u A = 1 ↔ integerReduction u A = 1
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- No strong-approximation or lift-existence premise is left in this theorem. -/
theorem fromGammaThree_surjective (u : ℕ) : Function.Surjective (fromGammaThree u) := by
  intro g
  obtain ⟨A, hA, hThree⟩ := PrimePowerSL2Lift.kernel_lift_in_Gamma_three u g
  refine ⟨⟨A, hThree⟩, ?_⟩
  exact Subtype.ext hA

abbrev GammaQuotient (u : ℕ) := GammaThree ⧸ GammaInside u

/-- The canonical group isomorphism for the manuscript's exact realization. -/
noncomputable def canonicalEquiv (u : ℕ) : GammaQuotient u ≃* Level u :=
  (QuotientGroup.quotientMulEquivOfEq (fromGammaThree_kernel u).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (fromGammaThree u)
      (fromGammaThree_surjective u))

/-- Exact cardinality of Gamma(3)/Gamma(3^(u+1)). -/
theorem card_GammaQuotient (u : ℕ) : Nat.card (GammaQuotient u) = 3 ^ (3 * u) :=
  (Nat.card_congr (canonicalEquiv u).toEquiv).trans (card_Level u)

/-- The exact manuscript level H_m and its b^m cardinality. -/
theorem card_sampled_quotient (ell m : ℕ) :
    Nat.card (GammaQuotient (ell * m)) = (3 ^ (3 * ell)) ^ m :=
  (Nat.card_congr (canonicalEquiv (ell * m)).toEquiv).trans (card_H ell m)

/-- The genuine integer quotient inherits the tower's coherent set labels. -/
noncomputable def quotientWordEquiv (ell m : ℕ) :
    GammaQuotient (ell * m) ≃
      CongruenceDigits.Words (CongruenceDigits.branching ell) m :=
  (canonicalEquiv (ell * m)).toEquiv.trans (CongruenceDigits.wordEquiv ell m)


/-- The high congruence subgroup is genuinely contained in Gamma(3). -/
theorem GammaHigh_le_GammaThree (u : ℕ) : GammaHigh u ≤ GammaThree := by
  intro A hA
  change integerReduction u A = 1 at hA
  change integerReduction 0 A = 1
  calc
    _ = slReduction (Nat.zero_le u) (integerReduction u A) :=
      (integerReduction_compat (Nat.zero_le u) A).symm
    _ = 1 := by rw [hA, map_one]

/-- The canonical isomorphism sends every integer representative to its reduction. -/
@[simp] theorem canonicalEquiv_mk (u : ℕ) (A : GammaThree) :
    canonicalEquiv u (QuotientGroup.mk A) = fromGammaThree u A := rfl

/-- Natural quotient reduction transported through the proved canonical isomorphisms. -/
noncomputable def quotientReduce {u v : ℕ} (hvu : v ≤ u) :
    GammaQuotient u →* GammaQuotient v :=
  (canonicalEquiv v).symm.toMonoidHom.comp
    ((reduce hvu).comp (canonicalEquiv u).toMonoidHom)

/-- This is exactly reduction of the same integer representative. -/
@[simp] theorem quotientReduce_mk {u v : ℕ} (hvu : v ≤ u) (A : GammaThree) :
    quotientReduce hvu (QuotientGroup.mk A) = QuotientGroup.mk A := by
  apply (canonicalEquiv v).injective
  change canonicalEquiv v ((canonicalEquiv v).symm
    (reduce hvu (canonicalEquiv u (QuotientGroup.mk A)))) = _
  rw [MulEquiv.apply_symm_apply, canonicalEquiv_mk, canonicalEquiv_mk]
  exact fromGammaThree_compat hvu A
end FractionalDimension.CanonicalCongruenceQuotient
