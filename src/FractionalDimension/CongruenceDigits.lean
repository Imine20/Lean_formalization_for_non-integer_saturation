import FractionalDimension.CongruenceTower
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Coherent finite prefix labels for the actual nonabelian group tower

Each fiber of the genuine group projection has b elements. Choosing an ordering
of each fiber gives a plain set equivalence to words of length m. The equivalence
preserves prefixes and makes no identification of the group law with coordinate
addition. These are the labels used by the manuscript's fractional carrier.
-/

namespace FractionalDimension.CongruenceDigits

open CongruenceTower

abbrev branching (ell : ℕ) : ℕ := 3 ^ (3 * ell)

/-- An exact recursive representation of words with m alphabet positions. -/
noncomputable def Words (b : ℕ) : ℕ → Type
  | 0 => PUnit
  | m + 1 => Words b m × Fin b

/-- Enumerate the actual b children of a fixed lower-level group element. -/
noncomputable def fibreDigits (ell m : ℕ) (A : H ell m) :
    {B : H ell (m + 1) // prefixReduction (Nat.le_succ m) B = A} ≃ Fin (branching ell) := by
  classical
  let f : H ell (m + 1) →* H ell m := prefixReduction (Nat.le_succ m)
  let x := Classical.choose (prefixReduction_surjective (ell := ell) (Nat.le_succ m) A)
  have hx := Classical.choose_spec (prefixReduction_surjective (ell := ell) (Nat.le_succ m) A)
  have e : {B : H ell (m + 1) // f B = A} ≃ f.ker := by
    have hx' : f x = A := hx
    have e0 := f.fiberEquivKer x
    change {B : H ell (m + 1) // f B = f x} ≃ f.ker at e0
    rw [hx'] at e0
    exact e0
  have hc : Fintype.card f.ker = Fintype.card (Fin (branching ell)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using card_prefixReduction_kernel ell m
  exact e.trans (Fintype.equivOfCardEq hc)

/-- Split one genuine group element into its prefix and its chosen fiber label. -/
noncomputable def branchEquiv (ell m : ℕ) :
    H ell (m + 1) ≃ H ell m × Fin (branching ell) :=
  (Equiv.sigmaFiberEquiv (prefixReduction (ell := ell) (Nat.le_succ m))).symm.trans
    ((Equiv.sigmaCongrRight (fibreDigits ell m)).trans
      (Equiv.sigmaEquivProd (H ell m) (Fin (branching ell))))

@[simp] theorem branchEquiv_prefix (ell m : ℕ) (A : H ell (m + 1)) :
    (branchEquiv ell m A).1 = prefixReduction (Nat.le_succ m) A := rfl

/-- The entire group tower is labeled by compatible words, as a family of sets. -/
noncomputable def wordEquiv (ell : ℕ) : (m : ℕ) → H ell m ≃ Words (branching ell) m
  | 0 => by
    haveI : Subsingleton (H ell 0) := by
      change Subsingleton (Level (ell * 0))
      rw [Nat.mul_zero]
      infer_instance
    exact
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun w => by cases w; rfl }
  | m + 1 =>
    (branchEquiv ell m).trans (Equiv.prodCongr (wordEquiv ell m) (Equiv.refl _))

/-- Dropping the last digit is exactly the original group prefix reduction. -/
@[simp] theorem wordEquiv_succ_prefix (ell m : ℕ) (A : H ell (m + 1)) :
    (wordEquiv ell (m + 1) A).1 =
      wordEquiv ell m (prefixReduction (Nat.le_succ m) A) := rfl

end FractionalDimension.CongruenceDigits
