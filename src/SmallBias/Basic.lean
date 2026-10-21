import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators
namespace SmallBias
abbrev Bits (n : ℕ) := Fin n → ZMod 2
noncomputable def sign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1
noncomputable def chi {n : ℕ} (u x : Bits n) : ℝ := sign (∑ j, u j * x j)

lemma sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  have h (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 from rfl]

lemma chi_add {n : ℕ} (u x y : Bits n) : chi u (x+y) = chi u x * chi u y := by
  simp only [chi, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign_add]

lemma chi_symm {n : ℕ} (u x : Bits n) : chi u x = chi x u := by
  simp only [chi, mul_comm]

@[simp] lemma chi_zero {n : ℕ} (x : Bits n) : chi 0 x = 1 := by simp [chi, sign]
@[simp] lemma chi_sq {n : ℕ} (u x : Bits n) : chi u x ^ 2 = 1 := by
  unfold chi sign
  split_ifs <;> norm_num
lemma chi_cases {n : ℕ} (u x : Bits n) : chi u x = 1 ∨ chi u x = -1 := by
  unfold chi sign; split_ifs <;> simp
lemma bits_add_self {n : ℕ} (x : Bits n) : x+x=0 := by
  ext j
  change x j + x j = 0
  calc x j + x j = (2 : ZMod 2) * x j := by ring
       _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]
end SmallBias

namespace SmallBias
open scoped BigOperators
lemma chi_single {n : ℕ} (u : Bits n) (j : Fin n) (hj : u j ≠ 0) :
    chi u (Pi.single j 1) = -1 := by
  classical
  simp [chi, Pi.single_apply, sign, hj]

lemma exists_chi_neg {n : ℕ} (u : Bits n) (hu : u ≠ 0) : ∃ z, chi u z = -1 := by
  classical
  have : ∃ j, u j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  obtain ⟨j,hj⟩ := this
  exact ⟨Pi.single j 1, chi_single u j hj⟩

noncomputable def translate {n : ℕ} (z : Bits n) : Bits n ≃ Bits n where
  toFun x := x+z
  invFun x := x+z
  left_inv x := by change (x+z)+z=x; rw [add_assoc, bits_add_self, add_zero]
  right_inv x := by change (x+z)+z=x; rw [add_assoc, bits_add_self, add_zero]

lemma sum_chi_eq_zero {n : ℕ} (u : Bits n) (hu : u ≠ 0) : ∑ x, chi u x = 0 := by
  obtain ⟨z,hz⟩ := exists_chi_neg u hu
  have h := (translate z).sum_comp (chi u)
  change (∑ x, chi u (x+z)) = ∑ x, chi u x at h
  simp_rw [chi_add, hz, mul_neg_one] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_chi {n : ℕ} (u : Bits n) :
    ∑ x, chi u x = if u=0 then (Fintype.card (Bits n) : ℝ) else 0 := by
  classical
  split_ifs with h
  · subst u; simp
  · exact sum_chi_eq_zero u h

lemma chi_mul {n : ℕ} (u v x : Bits n) : chi u x * chi v x = chi (u+v) x := by
  rw [chi_symm u x, chi_symm v x, ← chi_add, chi_symm]

lemma add_eq_zero_iff {n : ℕ} (u v : Bits n) : u+v=0 ↔ u=v := by
  constructor
  · intro h
    have := congrArg (fun z => z+v) h
    simpa only [add_assoc, bits_add_self, add_zero, zero_add] using this
  · rintro rfl; exact bits_add_self _

lemma orthogonality {n : ℕ} (u v : Bits n) :
    ∑ x, chi u x * chi v x = if u=v then (Fintype.card (Bits n) : ℝ) else 0 := by
  simp_rw [chi_mul]
  rw [sum_chi]
  simp only [add_eq_zero_iff]
end SmallBias
