import FractionalDimension.ConductorAlgebra

namespace FractionalDimension.SquareZeroKernel
open Matrix
open scoped MatrixGroups
variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R →+* S)
abbrev J := f.toAddMonoidHom.ker
abbrev Coordinates := J f × J f × J f
abbrev Kernel := (SpecialLinearGroup.map (n := Fin 2) f).ker
variable (h : ∀ x y : J f, (x : R) * (y : R) = 0)

def fromCoordinates (p : Coordinates f) : Kernel f := by
  let a : R := p.1
  let b : R := p.2.1
  let c : R := p.2.2
  have ha : f a = 0 := p.1.2
  have hb : f b = 0 := p.2.1.2
  have hc : f c = 0 := p.2.2.2
  refine ⟨⟨!![1+a, b; c, 1-a], ?_⟩, ?_⟩
  · simp only [Matrix.det_fin_two_of]
    have haa := h p.1 p.1
    have hbc := h p.2.1 p.2.2
    change a*a = 0 at haa
    change b*c = 0 at hbc
    linear_combination -haa-hbc
  · apply SpecialLinearGroup.ext
    intro i j
    change f ((!![1+a, b; c, 1-a] : Matrix (Fin 2) (Fin 2) R) i j) =
      (1 : Matrix (Fin 2) (Fin 2) S) i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]

def toCoordinates (g : Kernel f) : Coordinates f := by
  have hg : SpecialLinearGroup.map f g.1 = 1 := g.2
  have he (i j : Fin 2) := congrArg (fun B : SL(2, S) => B i j) hg
  refine (⟨g.1 0 0 - 1, ?_⟩, ⟨g.1 0 1, ?_⟩, ⟨g.1 1 0, ?_⟩)
  · change f (g.1 0 0 - 1) = 0
    simpa using sub_eq_zero.mpr (he 0 0)
  · exact he 0 1
  · exact he 1 0

include h in
theorem bottom_entry (g : Kernel f) : g.1 1 1 = 1 - (g.1 0 0 - 1) := by
  have hg : SpecialLinearGroup.map f g.1 = 1 := g.2
  have hd : f (g.1 1 1 - 1) = 0 := by
    have he := congrArg (fun B : SL(2, S) => B 1 1) hg
    simpa using sub_eq_zero.mpr he
  have hprod := h (toCoordinates f g).1 ⟨g.1 1 1 - 1, hd⟩
  have hbc := h (toCoordinates f g).2.1 (toCoordinates f g).2.2
  have hdet := g.1.2
  simp only [Matrix.det_fin_two] at hdet
  change (g.1 0 0 - 1) * (g.1 1 1 - 1) = 0 at hprod
  change g.1 0 1 * g.1 1 0 = 0 at hbc
  linear_combination hdet - hprod + hbc

def kernelEquiv : Kernel f ≃ Coordinates f where
  toFun := toCoordinates f
  invFun := fromCoordinates f h
  left_inv g := by
    apply Subtype.ext
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [fromCoordinates, toCoordinates]
    exact (bottom_entry f h g).symm
  right_inv p := by
    rcases p with ⟨a,b,c⟩
    apply Prod.ext
    · apply Subtype.ext; simp [toCoordinates, fromCoordinates]
    · apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem fromCoordinates_add (p q : Coordinates f) :
    fromCoordinates f h (p+q) = fromCoordinates f h p * fromCoordinates f h q := by
  apply Subtype.ext
  apply SpecialLinearGroup.ext
  intro i j
  have haa := h p.1 q.1
  have hbc := h p.2.1 q.2.2
  have hab := h p.1 q.2.1
  have hba := h p.2.1 q.1
  have hca := h p.2.2 q.1
  have hac := h p.1 q.2.2
  have hcb := h p.2.2 q.2.1
  change (!![1 + ((p+q).1 : R), ((p+q).2.1 : R);
      ((p+q).2.2 : R), 1 - ((p+q).1 : R)] : Matrix (Fin 2) (Fin 2) R) i j =
    ((!![1 + (p.1 : R), (p.2.1 : R); (p.2.2 : R), 1 - (p.1 : R)] :
      Matrix (Fin 2) (Fin 2) R) *
      !![1 + (q.1 : R), (q.2.1 : R); (q.2.2 : R), 1 - (q.1 : R)]) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (linear_combination -haa-hbc) | (linear_combination -hab+hba) |
      (linear_combination -hca+hac) | (linear_combination -hcb-haa)

/-- Genuine group equivalence, with the additive law on the coordinate kernel. -/
def kernelMulEquiv : Multiplicative (Coordinates f) ≃* Kernel f where
  toEquiv := (Multiplicative.toAdd : Multiplicative (Coordinates f) ≃ Coordinates f).trans
    (kernelEquiv f h).symm
  map_mul' p q := fromCoordinates_add f h p.toAdd q.toAdd

include h in
theorem kernel_commutative (g t : Kernel f) : g*t = t*g := by
  obtain ⟨p, rfl⟩ := (kernelMulEquiv f h).surjective g
  obtain ⟨q, rfl⟩ := (kernelMulEquiv f h).surjective t
  rw [← map_mul, ← map_mul, mul_comm]

include h in
theorem card_kernel : Nat.card (Kernel f) = Nat.card (J f)^3 := by
  rw [Nat.card_congr (kernelEquiv f h), Nat.card_prod, Nat.card_prod]
  ring
end FractionalDimension.SquareZeroKernel
