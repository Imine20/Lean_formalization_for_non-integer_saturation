import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace FractionalDimension.PrimePowerSL2Count
open Matrix
open scoped MatrixGroups
abbrev R (u : ℕ) := ZMod (3 ^ (u + 1))
instance (u : ℕ) : NeZero (3 ^ (u + 1)) := ⟨by positivity⟩
/-- Reduction of entries from modulus `3^(u+1)` to modulus three. -/
def reduction (u : ℕ) : R u →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (by omega : u + 1 ≠ 0)) (ZMod 3)
/-- The actual SL₂ principal congruence kernel, with the standard mathlib map. -/
def H (u : ℕ) := (SpecialLinearGroup.map (n := Fin 2) (reduction u)).ker
/-- The additive reduction kernel for each off-diagonal coordinate. -/
abbrev K (u : ℕ) := (reduction u).toAddMonoidHom.ker
abbrev A (u : ℕ) := {a : R u // reduction u a = 1}

/-- Each residue-zero coordinate has exactly `3^u` choices. -/
theorem card_K (u : ℕ) : Nat.card (K u) = 3 ^ u := by
  have hr : (reduction u).toAddMonoidHom.range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective
      (dvd_pow_self 3 (by omega : u + 1 ≠ 0)))
  have hc := (K u).card_mul_index
  rw [AddSubgroup.index_ker, hr] at hc
  rw [Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (ZMod 3)) ≃+ ZMod 3).toEquiv,
    Nat.card_zmod, Nat.card_zmod] at hc
  have hp : 3 ^ (u + 1) = 3 ^ u * 3 := pow_succ _ _
  omega

noncomputable def aEquivK (u : ℕ) : A u ≃ K u where
  toFun a := ⟨a.1 - 1, by change reduction u (a.1 - 1) = 0; simp [a.2]⟩
  invFun b := ⟨b.1 + 1, by have hb : reduction u b.1 = 0 := b.2; simp [hb]⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp

theorem card_A (u : ℕ) : Nat.card (A u) = 3 ^ u :=
  (Nat.card_congr (aEquivK u)).trans (card_K u)

theorem unit_of_reduction_one (u : ℕ) (a : R u) (ha : reduction u a = 1) :
    IsUnit a := by
  have hn : ¬ 3 ∣ a.val := by
    intro h
    have hz : reduction u a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h
    have : (0 : ZMod 3) = 1 := hz.symm.trans ha
    exact zero_ne_one this
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_comm.mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr hn)).pow_right _

theorem mem_H_iff (u : ℕ) (g : SL(2, R u)) :
    g ∈ H u ↔ reduction u (g 0 0) = 1 ∧ reduction u (g 0 1) = 0 ∧
      reduction u (g 1 0) = 0 ∧ reduction u (g 1 1) = 1 := by
  change SpecialLinearGroup.map (reduction u) g = 1 ↔ _
  rw [SpecialLinearGroup.ext_iff]
  change (∀ i j : Fin 2, reduction u (g i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) ↔ _
  constructor
  · intro h
    exact ⟨by simpa using h 0 0, by simpa using h 0 1,
      by simpa using h 1 0, by simpa using h 1 1⟩
  · rintro ⟨h00, h01, h10, h11⟩ i j
    fin_cases i <;> fin_cases j <;> simp_all

noncomputable def fromParameters (u : ℕ) (p : A u × K u × K u) : H u := by
  let a := p.1.1
  let b := p.2.1.1
  let c := p.2.2.1
  have ha : reduction u a = 1 := p.1.2
  have hb : reduction u b = 0 := p.2.1.2
  have hc : reduction u c = 0 := p.2.2.2
  have hu := unit_of_reduction_one u a ha
  have hi := ZMod.mul_inv_of_unit a hu
  let g : SL(2, R u) := ⟨!![a, b; c, a⁻¹ * (1 + b * c)], by
    simp only [Matrix.det_fin_two_of]
    calc
      a * (a⁻¹ * (1 + b * c)) - b * c = (a * a⁻¹) * (1 + b * c) - b * c := by ring
      _ = 1 := by rw [hi]; ring⟩
  refine ⟨g, (mem_H_iff u g).mpr ⟨ha, hb, hc, ?_⟩⟩
  have him : reduction u a⁻¹ = 1 := by
    have hm := congrArg (reduction u) hi
    simpa [ha] using hm
  change reduction u (a⁻¹ * (1 + b * c)) = 1
  simp [him, hb, hc]

noncomputable def toParameters (u : ℕ) (g : H u) : A u × K u × K u :=
  let h := (mem_H_iff u g.1).mp g.2
  (⟨g.1 0 0, h.1⟩, ⟨g.1 0 1, h.2.1⟩, ⟨g.1 1 0, h.2.2.1⟩)

/-- Gauss coordinates on the genuine principal congruence subgroup. -/
noncomputable def kernelEquiv (u : ℕ) : H u ≃ A u × K u × K u where
  toFun := toParameters u
  invFun := fromParameters u
  left_inv g := by
    apply Subtype.ext
    apply SpecialLinearGroup.ext
    intro i j
    have h := (mem_H_iff u g.1).mp g.2
    have hu := unit_of_reduction_one u (g.1 0 0) h.1
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.1.property
    have he : (g.1 0 0)⁻¹ * (1 + g.1 0 1 * g.1 1 0) = g.1 1 1 := by
      apply hu.mul_left_cancel
      calc
        g.1 0 0 * ((g.1 0 0)⁻¹ * (1 + g.1 0 1 * g.1 1 0)) =
            1 + g.1 0 1 * g.1 1 0 := by
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
        _ = g.1 0 0 * g.1 1 1 := by linear_combination -hd
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact he
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Exact cardinality of the SL₂ principal congruence kernel at level `3^(u+1)`. -/
theorem card_H (u : ℕ) : Nat.card (H u) = 3 ^ (3 * u) := by
  rw [Nat.card_congr (kernelEquiv u), Nat.card_prod, Nat.card_prod,
    card_A, card_K]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

#print axioms reduction
#print axioms H
#print axioms card_K
#print axioms aEquivK
#print axioms card_A
#print axioms mem_H_iff
#print axioms fromParameters
#print axioms toParameters
#print axioms unit_of_reduction_one
#print axioms kernelEquiv
#print axioms card_H
end FractionalDimension.PrimePowerSL2Count
