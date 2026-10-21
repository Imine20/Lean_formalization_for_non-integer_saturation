import Bridge
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
set_option linter.unusedSectionVars false

namespace ErasureOperators20261016
open CSSHilbert
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev B (I : Type*) := I → ZMod 2
abbrev H (I : Type*) [Fintype I] := EuclideanSpace ℂ (B I)
def pairing (a b : B I) : ZMod 2 := ∑ i, a i * b i
lemma pairing_add (a b c : B I) : pairing (a+b) c = pairing a c + pairing b c := by
  simp [pairing, add_mul, Finset.sum_add_distrib]
lemma pairing_add_right (a b c : B I) : pairing a (b+c) = pairing a b + pairing a c := by
  simp [pairing, mul_add, Finset.sum_add_distrib]
lemma pairing_self_zero (a : B I) : a+a=0 := by ext i; exact CharTwo.add_self_eq_zero _
lemma character_sum (x : B I) :
    (∑ b : B I, sign (pairing b x)) = if x=0 then (Fintype.card (B I) : ℂ) else 0 := by
  classical
  by_cases hx : x=0
  · subst x; simp [pairing]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
    have hxi : x i = 1 := by
      have ht : ∀ z : ZMod 2, z ≠ 0 → z=1 := by decide
      exact ht _ hi
    let t : B I := Pi.single i 1
    have ht : pairing t x = 1 := by simp [pairing, t, Pi.single_apply, hxi]
    let e : B I ≃ B I :=
      { toFun := fun b => b+t
        invFun := fun b => b+t
        left_inv := by intro b; simp [add_assoc, pairing_self_zero]
        right_inv := by intro b; simp [add_assoc, pairing_self_zero] }
    have he := Equiv.sum_comp e (fun b => sign (pairing b x))
    change (∑ b, sign (pairing (b+t) x)) = _ at he
    simp only [pairing_add, ht, sign_add, CSSHilbert.sign_one, mul_neg_one,
      Finset.sum_neg_distrib] at he
    rw [if_neg hx]
    have : (2:ℂ) * ∑ b : B I, sign (pairing b x) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

lemma character_orthogonality (x y : B I) :
    (∑ b : B I, sign (pairing b x) * sign (pairing b y)) =
      if x=y then (Fintype.card (B I) : ℂ) else 0 := by
  simp_rw [← sign_add, ← pairing_add_right]
  rw [character_sum]
  have he : x+y=0 ↔ x=y := by
    constructor
    · intro h; have := congrArg (fun z => z+y) h; simpa [add_assoc, pairing_self_zero] using this
    · rintro rfl; exact pairing_self_zero x
  simp only [he]

/-- The actual translation followed by the diagonal character on amplitudes. -/
def pauli (a b : B I) : Module.End ℂ (H I) where
  toFun f := WithLp.toLp 2 (fun x => sign (pairing b (x+a)) * f (x+a))
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
@[simp] lemma pauli_apply (a b x : B I) (f : H I) :
    pauli a b f x = sign (pairing b (x+a)) * f (x+a) := rfl

def ket (y : B I) : H I := WithLp.toLp 2 (fun x => if x=y then 1 else 0)
def matrixUnit (x y : B I) : Module.End ℂ (H I) where
  toFun f := f y • ket x
  map_add' f g := by simp [add_smul]
  map_smul' c f := by simp [smul_smul]

def amplitude (x : B I) : H I →ₗ[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma amplitude_sum {J : Type*} (s : Finset J) (f : J → H I) (x : B I) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := map_sum (amplitude x) _ _

lemma fourier_matrixUnit (x y : B I) :
    matrixUnit x y = (Fintype.card (B I) : ℂ)⁻¹ •
      ∑ b : B I, sign (pairing b y) • pauli (x+y) b := by
  classical
  have hc : (Fintype.card (B I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  ext f z
  simp only [matrixUnit, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
    smul_eq_mul, ket, PiLp.toLp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, amplitude_sum, pauli_apply]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, character_orthogonality]
  by_cases hz : z=x
  · subst z
    have he : x+(x+y)=y := by rw [← add_assoc, pairing_self_zero, zero_add]
    rw [he]
    simp
  · have he : y ≠ z+(x+y) := by
      intro h
      have hx : x+(x+y)=y := by rw [← add_assoc, pairing_self_zero, zero_add]
      exact hz (add_right_cancel (h.symm.trans hx.symm))
    simp [hz, he]
lemma ket_expansion (f : H I) : f = ∑ y : B I, f y • ket y := by
  classical
  ext x
  simp [amplitude_sum, ket, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]

lemma operator_matrix_expansion (T : Module.End ℂ (H I)) :
    T = ∑ x : B I, ∑ y : B I, (T (ket y) x) • matrixUnit x y := by
  classical
  ext f z
  conv_lhs => rw [ket_expansion f]
  simp only [map_sum, map_smul, amplitude_sum, PiLp.smul_apply, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [matrixUnit, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
    smul_eq_mul, ket, PiLp.toLp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [mul_comm (f y)]

/-- Explicit finite Fourier coefficients for every actual complex endomorphism. -/
lemma operator_fourier_expansion (T : Module.End ℂ (H I)) :
    T = ∑ x : B I, ∑ y : B I, (T (ket y) x) •
      ((Fintype.card (B I) : ℂ)⁻¹ •
        ∑ b : B I, sign (pairing b y) • pauli (x+y) b) := by
  simp_rw [← fourier_matrixUnit]
  exact operator_matrix_expansion T

lemma pauli_span : Submodule.span ℂ (Set.range (fun p : B I × B I => pauli p.1 p.2)) = ⊤ := by
  apply top_unique
  intro T _
  rw [operator_matrix_expansion T]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  rw [fourier_matrixUnit]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(x+y,b),rfl⟩

lemma pauli_card_finrank :
    Fintype.card (B I × B I) = Module.finrank ℂ (Module.End ℂ (H I)) := by
  rw [Fintype.card_prod, Module.finrank_linearMap, finrank_euclideanSpace]
/-- The genuine Fourier family is an operator basis, not just a generating set. -/
def pauliBasis : Module.Basis (B I × B I) ℂ (Module.End ℂ (H I)) :=
  basisOfTopLeSpanOfCardEqFinrank (fun p => pauli p.1 p.2)
    (by rw [pauli_span]) pauli_card_finrank
lemma pauli_count : Fintype.card (B I × B I) = 4 ^ Fintype.card I := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
  rw [← mul_pow]
  rfl

/-- On Fin n this is literally the frozen global X(a)Z(b), including its phase. -/
lemma pauli_fin_eq_P {n : ℕ} (a b : Bits n) : pauli a b = CSSHilbert.P a b := rfl
lemma actual_P_span (n : ℕ) :
    Submodule.span ℂ (Set.range (fun p : Bits n × Bits n => CSSHilbert.P p.1 p.2)) = ⊤ :=
  pauli_span

end
end ErasureOperators20261016
