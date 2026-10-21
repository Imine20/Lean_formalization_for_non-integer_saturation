import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual complex operators on the computational Hilbert space. -/
namespace CSSHilbert
open scoped BigOperators
abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (Bits n)

def dot {n : ℕ} (a b : Bits n) : ZMod 2 := ∑ i, a i * b i

theorem dot_add_left {n} (a b c : Bits n) : dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_add_right {n} (a b c : Bits n) : dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_comm {n} (a b : Bits n) : dot a b = dot b a := by simp [dot, mul_comm]
@[simp] theorem dot_zero {n} (a : Bits n) : dot a 0 = 0 := by simp [dot]

def sign (t : ZMod 2) : ℂ := if t = 0 then 1 else -1
@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
theorem sign_add (s t : ZMod 2) : sign (s+t) = sign s * sign t := by
  have hs : s = 0 ∨ s = 1 := by
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ht : t = 0 ∨ t = 1 := by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]
@[simp] theorem sign_sq (t : ZMod 2) : sign t * sign t = 1 := by
  by_cases h : t = 0 <;> simp [sign, h]
@[simp] theorem sign_ne_zero (t : ZMod 2) : sign t ≠ 0 := by
  by_cases h : t = 0 <;> simp [sign, h]
@[simp] theorem sign_eq_one (t : ZMod 2) : sign t = 1 ↔ t = 0 := by
  fin_cases t <;> norm_num [sign]
@[simp] theorem conj_sign (t : ZMod 2) : star (sign t) = sign t := by
  by_cases h : t = 0 <;> simp [sign, h]
@[simp] theorem bits_add_self {n} (a : Bits n) : a+a=0 := by
  ext i
  exact CharTwo.add_self_eq_zero _

/-- Translation of computational amplitudes. -/
noncomputable def X {n} (a : Bits n) : Hilbert n →ₗ[ℂ] Hilbert n where
  toFun f := WithLp.toLp 2 (fun x => f (x+a))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
/-- Diagonal binary character, with the actual complex sign. -/
noncomputable def Z {n} (b : Bits n) : Hilbert n →ₗ[ℂ] Hilbert n where
  toFun f := WithLp.toLp 2 (fun x => sign (dot b x) * f x)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]
@[simp] theorem X_apply {n} (a x : Bits n) (f : Hilbert n) : X a f x = f (x+a) := rfl
@[simp] theorem Z_apply {n} (b x : Bits n) (f : Hilbert n) : Z b f x = sign (dot b x)*f x := rfl

theorem X_add {n} (a b : Bits n) : X (a+b) = (X a).comp (X b) := by
  ext f x
  change f (x+(a+b)) = f ((x+a)+b)
  rw [add_assoc]
theorem Z_add {n} (a b : Bits n) : Z (a+b) = (Z a).comp (Z b) := by
  ext f x
  simp [dot_add_left, sign_add, mul_assoc]
@[simp] theorem X_zero {n} : X (0 : Bits n) = LinearMap.id := by
  ext f x
  change f (x+0) = f x
  rw [add_zero]
@[simp] theorem Z_zero {n} : Z (0 : Bits n) = LinearMap.id := by ext; simp [dot]
@[simp] theorem X_involution {n} (a : Bits n) : (X a).comp (X a) = LinearMap.id := by
  rw [← X_add, bits_add_self, X_zero]
@[simp] theorem Z_involution {n} (a : Bits n) : (Z a).comp (Z a) = LinearMap.id := by
  rw [← Z_add, bits_add_self, Z_zero]

theorem XZ_commutation {n} (a b : Bits n) :
    (X a).comp (Z b) = sign (dot b a) • (Z b).comp (X a) := by
  ext f x
  simp only [LinearMap.comp_apply, X_apply, Z_apply, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, dot_add_right, sign_add]
  ring

/-- Inner products are preserved, hence these involutions are unitary. -/
theorem X_inner {n} (a : Bits n) (f g : Hilbert n) :
    inner ℂ (X a f) (X a g) = inner ℂ f g := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : Bits n ≃ Bits n :=
    { toFun := fun x => x+a
      invFun := fun x => x+a
      left_inv := by intro x; simp [add_assoc, ← add_assoc x a a]
      right_inv := by intro x; simp [add_assoc, ← add_assoc x a a] }
  exact Equiv.sum_comp e (fun x => inner ℂ (f x) (g x))

theorem Z_inner {n} (b : Bits n) (f g : Hilbert n) :
    inner ℂ (Z b f) (Z b g) = inner ℂ f g := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  change inner ℂ (sign (dot b x) * f x) (sign (dot b x) * g x) = _
  unfold sign
  split_ifs <;> simp

noncomputable def unitaryX {n} (a : Bits n) : Hilbert n ≃ₗᵢ[ℂ] Hilbert n :=
  LinearIsometryEquiv.ofSurjective
    (LinearMap.isometryOfInner (X a) (X_inner a))
    (fun f => ⟨X a f, by have h := LinearMap.congr_fun (X_involution a) f; exact h⟩)

noncomputable def unitaryZ {n} (b : Bits n) : Hilbert n ≃ₗᵢ[ℂ] Hilbert n :=
  LinearIsometryEquiv.ofSurjective
    (LinearMap.isometryOfInner (Z b) (Z_inner b))
    (fun f => ⟨Z b f, by have h := LinearMap.congr_fun (Z_involution b) f; exact h⟩)
end CSSHilbert
