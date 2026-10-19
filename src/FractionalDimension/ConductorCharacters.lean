import FractionalDimension.ConductorRestriction
import FractionalDimension.ConicRoots
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace FractionalDimension.ConductorCharacters
open Finset AddChar
abbrev C (k : ℕ) := ZMod (3^k) × ZMod (3^k) × ZMod (3^k)

def pairing (k : ℕ) (A X : C k) : ZMod (3^k) :=
  2*A.1*X.1 + A.2.1*X.2.2 + A.2.2*X.2.1

noncomputable def character (k : ℕ) (A : C k) : AddChar (C k) ℂ where
  toFun X := ZMod.stdAddChar (pairing k A X)
  map_zero_eq_one' := by simp [pairing]
  map_add_eq_mul' X Y := by
    rw [← map_add_eq_mul]
    congr 1
    simp only [pairing, Prod.fst_add, Prod.snd_add]
    ring

@[simp] theorem character_apply (k : ℕ) (A X : C k) :
    character k A X = ZMod.stdAddChar (pairing k A X) := rfl

theorem pairing_comm (k : ℕ) (A X : C k) : pairing k A X = pairing k X A := by
  simp only [pairing]; ring

theorem pairing_add_left (k : ℕ) (A B X : C k) :
    pairing k (A+B) X = pairing k A X + pairing k B X := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]; ring

theorem pairing_nondegenerate (k : ℕ) (A : C k)
    (h : ∀ X, pairing k A X = 0) : A = 0 := by
  have ha := h (1,0,0)
  have hb := h (0,0,1)
  have hc := h (0,1,0)
  simp only [pairing, mul_one, mul_zero, add_zero, zero_add] at ha hb hc
  have hu : IsUnit (2 : ZMod (3^k)) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    exact_mod_cast (show Nat.Coprime 2 (3^k) from (by decide : Nat.Coprime 2 3).pow_right k)
  have haa : A.1 = 0 := hu.mul_left_cancel (by simpa using ha)
  exact Prod.ext haa (Prod.ext hb hc)

theorem character_injective (k : ℕ) : Function.Injective (character k) := by
  intro A B h
  have hp : ∀ X, pairing k (A-B) X = 0 := by
    intro X
    have hh := ZMod.injective_stdAddChar (congrArg (fun f : AddChar (C k) ℂ => f X) h)
    change pairing k A X = pairing k B X at hh
    simp only [pairing, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination hh
  exact sub_eq_zero.mp (pairing_nondegenerate k (A-B) hp)

theorem character_ne_one (k : ℕ) {A : C k} (hA : A ≠ 0) : character k A ≠ 1 := by
  intro h
  apply hA
  apply pairing_nondegenerate k A
  intro X
  apply ZMod.injective_stdAddChar
  simpa [character_apply] using congrArg (fun f : AddChar (C k) ℂ => f X) h

theorem sum_character (k : ℕ) (A : C k) :
    ∑ X : C k, character k A X = if A = 0 then ((3^(3*k) : ℕ) : ℂ) else 0 := by
  classical
  by_cases hA : A = 0
  · subst A
    simp [character_apply, pairing, Fintype.card_prod, ZMod.card, ← pow_add,
      show k+(k+k) = 3*k by omega]
  · rw [if_neg hA]
    exact AddChar.sum_eq_zero_of_ne_one (character_ne_one k hA)

theorem sum_dual (k : ℕ) (X : C k) :
    ∑ A : C k, character k A X = if X = 0 then ((3^(3*k) : ℕ) : ℂ) else 0 := by
  simpa only [character_apply, pairing_comm k _ X] using sum_character k X

end FractionalDimension.ConductorCharacters
