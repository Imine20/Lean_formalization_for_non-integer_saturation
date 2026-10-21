import Bridge.Operators
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace CSSHilbert
open scoped BigOperators

/-- Binary annihilator, defined by the actual character pairing. -/
def perp {n} (C : Submodule (ZMod 2) (Bits n)) : Submodule (ZMod 2) (Bits n) where
  carrier := {x | ∀ b ∈ C, dot b x = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy b hb; rw [dot_add_right, hx b hb, hy b hb, add_zero]
  smul_mem' := by
    intro c x hx b hb
    fin_cases c
    · change dot b ((0 : ZMod 2) • x) = 0
      simp [dot]
    · change dot b ((1 : ZMod 2) • x) = 0
      simpa only [one_smul] using hx b hb

/-- The genuine common +1 eigenspace of all supplied original rows. -/
def rowCode {n} {ι κ : Type*} (hx : ι → Bits n) (hz : κ → Bits n) :
    Submodule ℂ (Hilbert n) where
  carrier := {f | (∀ i, X (hx i) f = f) ∧ ∀ j, Z (hz j) f = f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro i; simp [map_add, hf.1 i, hg.1 i]
    · intro j; simp [map_add, hf.2 j, hg.2 j]
  smul_mem' := by
    intro c f hf
    constructor
    · intro i; simp [map_smul, hf.1 i]
    · intro j; simp [map_smul, hf.2 j]

def xInvariant {n} (f : Hilbert n) : Submodule (ZMod 2) (Bits n) where
  carrier := {a | X a f = f}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change X (a+b) f = f
    rw [X_add, LinearMap.comp_apply, hb, ha]
  smul_mem' := by
    intro c a ha
    fin_cases c
    · change X ((0 : ZMod 2) • a) f = f
      simp
    · change X ((1 : ZMod 2) • a) f = f
      change X a f = f at ha
      simpa only [one_smul] using ha

def zInvariant {n} (f : Hilbert n) : Submodule (ZMod 2) (Bits n) where
  carrier := {b | Z b f = f}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change Z (a+b) f = f
    rw [Z_add, LinearMap.comp_apply, hb, ha]
  smul_mem' := by
    intro c b hb
    fin_cases c
    · change Z ((0 : ZMod 2) • b) f = f
      simp
    · change Z ((1 : ZMod 2) • b) f = f
      change Z b f = f at hb
      simpa only [one_smul] using hb

theorem fixed_span_iff {n} {ι κ : Type*} (hx : ι → Bits n) (hz : κ → Bits n)
    (f : Hilbert n) : f ∈ rowCode hx hz ↔
    (∀ a ∈ Submodule.span (ZMod 2) (Set.range hx), X a f = f) ∧
    (∀ b ∈ Submodule.span (ZMod 2) (Set.range hz), Z b f = f) := by
  constructor
  · intro h
    constructor
    · change Submodule.span (ZMod 2) (Set.range hx) ≤ xInvariant f
      exact Submodule.span_le.mpr (by rintro a ⟨i, rfl⟩; exact h.1 i)
    · change Submodule.span (ZMod 2) (Set.range hz) ≤ zInvariant f
      exact Submodule.span_le.mpr (by rintro b ⟨j, rfl⟩; exact h.2 j)
  · intro h
    exact ⟨fun i => h.1 _ (Submodule.subset_span ⟨i, rfl⟩),
      fun j => h.2 _ (Submodule.subset_span ⟨j, rfl⟩)⟩

/-- The support-and-coset description is a proved predicate on Hilbert vectors. -/
def cosetCode {n} (CX CZ : Submodule (ZMod 2) (Bits n)) : Submodule ℂ (Hilbert n) where
  carrier := {f | (∀ x, x ∉ perp CZ → f x = 0) ∧
    ∀ a ∈ CX, ∀ x, f (x+a) = f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx],
      fun a ha x => by simp [hf.2 a ha x, hg.2 a ha x]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨fun x hx => by simp [hf.1 x hx],
      fun a ha x => by simp [hf.2 a ha x]⟩

theorem z_fixed_iff {n} (CZ : Submodule (ZMod 2) (Bits n)) (f : Hilbert n) :
    (∀ b ∈ CZ, Z b f = f) ↔ ∀ x, x ∉ perp CZ → f x = 0 := by
  classical
  constructor
  · intro h x hx
    have hex : ∃ b ∈ CZ, dot b x ≠ 0 := by simpa [perp] using hx
    obtain ⟨b, hb, hbx⟩ := hex
    have he := congrArg (fun g : Hilbert n => g x) (h b hb)
    change sign (dot b x) * f x = f x at he
    simp [sign, hbx] at he
    have : (2 : ℂ) * f x = 0 := by linear_combination -he
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · intro h b hb
    ext x
    change sign (dot b x) * f x = f x
    by_cases hx : x ∈ perp CZ
    · rw [hx b hb, sign_zero, one_mul]
    · rw [h x hx, mul_zero]

theorem rowCode_eq_cosetCode {n} {ι κ : Type*} (hx : ι → Bits n) (hz : κ → Bits n) :
    rowCode hx hz = cosetCode (Submodule.span (ZMod 2) (Set.range hx))
      (Submodule.span (ZMod 2) (Set.range hz)) := by
  ext f
  rw [fixed_span_iff]
  change _ ↔ (∀ x, x ∉ perp _ → f x = 0) ∧ _
  rw [← z_fixed_iff]
  constructor
  · intro h
    exact ⟨h.2, fun a ha x => congrArg (fun g : Hilbert n => g x) (h.1 a ha)⟩
  · intro h
    exact ⟨fun a ha => by ext x; exact h.2 a ha x, h.1⟩
end CSSHilbert
