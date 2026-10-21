import FractionalDimension.CentralizerCount
import FractionalDimension.PrimePowerSL2Count
import Mathlib.GroupTheory.GroupAction.Quotient

namespace FractionalDimension.PrimitiveOrbit
open Matrix
open scoped MatrixGroups
open FractionalDimension.ConductorAlgebra
open FractionalDimension.PrimePowerSL2Count

/-- Conjugation through a genuine monoid homomorphism from a group. -/
def conjugationAction {G T : Type*} [Group G] [Monoid T] (f : G →* T) : MulAction G T where
  smul g x := f g * x * f g⁻¹
  one_smul x := by
    change f 1 * x * f (1 : G)⁻¹ = x
    simp
  mul_smul g h x := by
    change f (g*h) * x * f (g*h)⁻¹ = f g * (f h * x * f h⁻¹) * f g⁻¹
    simp [map_mul, mul_assoc]

def inclusion (u : ℕ) : H u →* M₂ (R u) where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual conjugation orbit under the liftable Γ(3) subgroup. -/
def Orbit (u : ℕ) (A : M₂ (R u)) : Set (M₂ (R u)) :=
  letI := conjugationAction (inclusion u)
  MulAction.orbit (H u) A

/-- An orbit-cardinality estimate proved from the actual group and actual primitive centralizer. -/
theorem orbit_lower (u : ℕ) (a b c : R u) (hp : CentralizerCount.Primitive u a b c) :
    3^(3*u) ≤ Nat.card (Orbit u (traceless a b c)) * (4*3^(u+1)) := by
  classical
  letI := conjugationAction (inclusion u)
  let A := traceless a b c
  let S := MulAction.stabilizer (H u) A
  letI : Fintype (H u) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbit (H u) A) := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  let C := CentralizerCount.Centralizer A
  letI : Fintype C := Fintype.ofFinite _
  let f : S → C := fun g => ⟨g.1.1, by
    change inclusion u g.1 * A = A * inclusion u g.1
    have hg : inclusion u g.1 * A * inclusion u g.1⁻¹ = A := g.2
    have hh := congrArg (fun B : M₂ (R u) => B * inclusion u g.1) hg
    simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using hh⟩
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : C => z.1) he
  have hs := Fintype.card_le_of_injective f hf
  have hc := CentralizerCount.card_primitive u a b c hp
  simp only [← Nat.card_eq_fintype_card] at hs
  have he := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (H u) A
  simp only [← Nat.card_eq_fintype_card] at he
  rw [card_H] at he
  change Nat.card (S) ≤ Nat.card C at hs
  have hb : Nat.card S ≤ 4*3^(u+1) := hs.trans hc
  change 3^(3*u) ≤ Nat.card (MulAction.orbit (H u) A) * (4*3^(u+1))
  rw [← he]
  exact Nat.mul_le_mul_left _ hb

/-- Explicit quadratic lower bound in the modulus, with no orbit certificate as a hypothesis. -/
theorem orbit_quadratic (u : ℕ) (a b c : R u) (hp : CentralizerCount.Primitive u a b c) :
    3^(2*(u+1)) ≤ 108 * Nat.card (Orbit u (traceless a b c)) := by
  have h := orbit_lower u a b c hp
  have hp3 : 3^(2*(u+1)) * 3^(u+1) = 27 * 3^(3*u) := by
    rw [← pow_add]
    have he : 2*(u+1)+(u+1) = 3*u+3 := by omega
    rw [he, pow_add]
    ring
  have hpos : 0 < 3^(u+1) := by positivity
  nlinarith
/-- The floor/ceiling conductor split loses at most the explicit factor 324. -/
theorem orbit_conductor_scale (n : ℕ) (hn : 2 ≤ n)
    (a b c : R (n/2-1)) (hp : CentralizerCount.Primitive (n/2-1) a b c) :
    3^n ≤ 324 * Nat.card (Orbit (n/2-1) (traceless a b c)) := by
  have h := orbit_quadratic (n/2-1) a b c hp
  have he : n ≤ 2*((n/2-1)+1)+1 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he
  rw [pow_succ] at hpow
  nlinarith
end FractionalDimension.PrimitiveOrbit
