import FractionalDimension.ConicRoots

namespace FractionalDimension.CentralizerCount
open Matrix
open scoped MatrixGroups
open FractionalDimension.ConductorAlgebra

/-- Actual SL₂ centralizer, not an abstract stabilizer with an assumed cardinality. -/
abbrev Centralizer {R : Type*} [CommRing R] (A : M₂ R) :=
  {g : SL(2, R) // (g : M₂ R)*A = A*(g : M₂ R)}

private theorem card_of_polynomial (k : ℕ) (a b c : ZMod (3^(k+1)))
    (hpoly : ∀ B : M₂ (ZMod (3^(k+1))),
      B * traceless a b c = traceless a b c * B →
      ∃ s t : ZMod (3^(k+1)), B = s • (1 : M₂ (ZMod (3^(k+1)))) + t • traceless a b c) :
    Nat.card (Centralizer (traceless a b c)) ≤ 4*3^(k+1) := by
  classical
  let R := ZMod (3^(k+1))
  let A := traceless a b c
  let C := Centralizer A
  let D := {p : R × R // p.1^2 + A.det*p.2^2 = 1}
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype D := Fintype.ofFinite D
  have hp : ∀ g : C, ∃ s t : R, (g.1 : M₂ R) = s • (1 : M₂ R) + t • A := by
    intro g
    exact hpoly g.1 g.2
  choose s t ht using hp
  let f : C → D := fun g => ⟨(s g,t g), by
    have hd := g.1.2
    rw [ht g, det_scalar_add] at hd
    exact hd⟩
  have hf : Function.Injective f := by
    intro g h he
    have he' := congrArg (fun p : D => p.1) he
    have hs : s g = s h := congrArg Prod.fst he'
    have htt : t g = t h := congrArg Prod.snd he'
    apply Subtype.ext
    apply SpecialLinearGroup.ext
    intro i j
    have hm : (g.1 : M₂ R) = (h.1 : M₂ R) := by rw [ht g, ht h, hs, htt]
    exact congrArg (fun B : M₂ R => B i j) hm
  have hc := Fintype.card_le_of_injective f hf
  have hd := ConicRoots.card_conic k A.det
  simp only [← Nat.card_eq_fintype_card] at hc hd
  exact hc.trans hd
/-- A complete centralizer count on the unit off-diagonal chart. -/
theorem card_unit_upper (k : ℕ) (a b c : ZMod (3^(k+1))) (hb : IsUnit b) :
    Nat.card (Centralizer (traceless a b c)) ≤ 4*3^(k+1) :=
  card_of_polynomial k a b c (fun B h => centralizer_of_unit_upper a b c hb B h)

/-- Primitive means genuinely nonzero reduction of the traceless matrix. -/
def Primitive (k : ℕ) (a b c : ZMod (3^(k+1))) : Prop :=
  ConicRoots.modThree k a ≠ 0 ∨ ConicRoots.modThree k b ≠ 0 ∨
    ConicRoots.modThree k c ≠ 0

/-- All primitive traceless centralizers, including nilpotents, satisfy the linear bound. -/
theorem card_primitive (k : ℕ) (a b c : ZMod (3^(k+1))) (hp : Primitive k a b c) :
    Nat.card (Centralizer (traceless a b c)) ≤ 4*3^(k+1) := by
  apply card_of_polynomial
  intro B h
  rcases hp with ha | hb | hc
  · exact centralizer_of_unit_diagonal a b c
      ((ConicRoots.unit_two (k+1)).mul ((ConicRoots.unit_iff_reduction k a).mpr ha)) B h
  · exact centralizer_of_unit_upper a b c ((ConicRoots.unit_iff_reduction k b).mpr hb) B h
  · exact centralizer_of_unit_lower a b c ((ConicRoots.unit_iff_reduction k c).mpr hc) B h

end FractionalDimension.CentralizerCount
