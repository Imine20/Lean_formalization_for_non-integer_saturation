import Mathlib.Algebra.Field.ZMod
import Bridge.Quotient
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finiteness

namespace CSSHilbert
noncomputable def pairing (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Bits n) where
  toFun a :=
    { toFun := dot a
      map_add' := dot_add_right a
      map_smul' := by
        intro c b
        fin_cases c
        · change dot a ((0 : ZMod 2) • b) = (0 : ZMod 2) * dot a b
          simp [dot]
        · change dot a ((1 : ZMod 2) • b) = (1 : ZMod 2) * dot a b
          simp }
  map_add' a b := by apply LinearMap.ext; intro c; exact dot_add_left a b c
  map_smul' c a := by
    apply LinearMap.ext
    intro b
    fin_cases c
    · change dot ((0 : ZMod 2) • a) b = (0 : ZMod 2) * dot a b
      simp [dot]
    · change dot ((1 : ZMod 2) • a) b = (1 : ZMod 2) * dot a b
      simp

theorem pairing_refl (n) : (pairing n).IsRefl := by
  intro a b h
  exact (dot_comm b a).trans h

theorem dot_separates {n} (a : Bits n) (h : ∀ b, dot a b = 0) : a=0 := by
  ext i
  have hi := h (Pi.single i 1)
  simpa [dot, Pi.single_apply] using hi

theorem pairing_nondegenerate (n) : (pairing n).Nondegenerate := by
  constructor
  · intro a ha
    exact dot_separates a ha
  · intro a ha
    apply dot_separates a
    intro b
    exact (dot_comm a b).trans (ha b)

theorem perp_eq_orthogonal {n} (C : Submodule (ZMod 2) (Bits n)) :
    perp C = (pairing n).orthogonal C := by rfl

theorem perp_perp {n} (C : Submodule (ZMod 2) (Bits n)) : perp (perp C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal (pairing_nondegenerate n) (pairing_refl n) C

theorem finrank_perp {n} (C : Submodule (ZMod 2) (Bits n)) :
    Module.finrank (ZMod 2) (perp C) = n - Module.finrank (ZMod 2) C := by
  rw [perp_eq_orthogonal]
  have hh := LinearMap.BilinForm.finrank_orthogonal (pairing_nondegenerate n) C
  simpa [Module.finrank_pi] using hh

theorem physicalDimension_pow {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (h : CX ≤ perp CZ) :
    Module.finrank ℂ (cosetCode CX CZ) =
      2 ^ (n - Module.finrank (ZMod 2) CZ - Module.finrank (ZMod 2) CX) := by
  rw [physicalDimension CX CZ h, Module.natCard_eq_pow_finrank (K := ZMod 2)]
  have hr := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have hq := (restrictedX CX CZ).finrank_quotient_add_finrank
  rw [hr, finrank_perp] at hq
  change Module.finrank (ZMod 2) (Cosets CX CZ) + Module.finrank (ZMod 2) CX =
    n - Module.finrank (ZMod 2) CZ at hq
  have hh : Module.finrank (ZMod 2) (Cosets CX CZ) =
      n - Module.finrank (ZMod 2) CZ - Module.finrank (ZMod 2) CX := by omega
  rw [hh]
  simp [Nat.card_eq_fintype_card]
end CSSHilbert
