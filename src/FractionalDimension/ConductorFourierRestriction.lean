import FractionalDimension.ConductorPrimitiveWeight

namespace FractionalDimension.ConductorCharacters
open ConductorRestriction
open scoped MatrixGroups

noncomputable def kernelRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (l k : ℕ) (hkl : k ≤ l) (ρ : Representation ℂ (G (l+k)) V) :
    Representation ℂ (Multiplicative (C k)) V :=
  ρ.comp ((HalfLevelKernel.K l k).subtype.comp
    (HalfLevelCoordinates.kernelEquiv l k hkl).toMonoidHom)

@[simp] theorem kernelRepresentation_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (l k : ℕ) (hkl : k ≤ l) (ρ : Representation ℂ (G (l+k)) V) (X : C k) :
    kernelRepresentation l k hkl ρ (Multiplicative.ofAdd X) =
      ρ ((HalfLevelCoordinates.kernelEquiv l k hkl (Multiplicative.ofAdd X)).val) := rfl

theorem last_kernel_cube_succ (m : ℕ) (hm : 1 ≤ m) (g : G (m+1))
    (hg : reduction (by omega : m ≤ m+1) g = 1) : g^3 = 1 := by
  let gK : HalfLevelKernel.K m 1 := ⟨g, hg⟩
  let e := HalfLevelCoordinates.kernelEquiv m 1 hm
  let X := e.symm gK
  have hX : X^3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • Multiplicative.toAdd X = 0
    change ((3 : ℕ) • (Multiplicative.toAdd X).1,
      (3 : ℕ) • (Multiplicative.toAdd X).2.1,
      (3 : ℕ) • (Multiplicative.toAdd X).2.2) = (0,0,0)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod (3^1)) = 0 from ZMod.natCast_self 3, zero_mul]
  have hh : gK^3 = 1 := by
    rw [← e.apply_symm_apply gK, ← map_pow, hX, map_one]
  exact congrArg Subtype.val hh

theorem last_kernel_cube (n : ℕ) (hn : 2 ≤ n) (g : G n)
    (hg : reduction (Nat.sub_le n 1) g = 1) : g^3 = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact last_kernel_cube_succ m (by omega) g hg

/-- No primitive-weight premise: actual last-kernel nontriviality supplies the vector. -/
theorem newConductor_primitive_weight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (l u : ℕ) (hkl : u+1 ≤ l) (ρ : Representation ℂ (G (l+(u+1))) V)
    (hρ : NewConductor (l+(u+1)) ρ) :
    ∃ A : C (u+1), CentralizerCount.Primitive u A.1 A.2.1 A.2.2 ∧
      ∃ v : V, projector (u+1) (kernelRepresentation l (u+1) hkl ρ) A v ≠ 0 := by
  obtain ⟨g,hg,hne⟩ := hρ
  have hl : l ≤ l+(u+1)-1 := by omega
  have hh := congrArg (reduction hl) hg
  rw [reduction_comp, map_one] at hh
  let gK : HalfLevelKernel.K l (u+1) := ⟨g,hh⟩
  let e := HalfLevelCoordinates.kernelEquiv l (u+1) hkl
  let Y := Multiplicative.toAdd (e.symm gK)
  have hcube : gK^3 = 1 := by
    apply Subtype.ext
    exact last_kernel_cube (l+(u+1)) (by omega) g hg
  have hY : (3 : ℕ) • Y = 0 := by
    have ht := congrArg (fun t => Multiplicative.toAdd (e.symm t)) hcube
    simpa only [map_pow, map_one] using ht
  apply exists_primitive_weight u (kernelRepresentation l (u+1) hkl ρ) Y hY
  change ρ (e (e.symm gK)).val ≠ 1
  simpa only [e.apply_symm_apply] using hne

end FractionalDimension.ConductorCharacters
