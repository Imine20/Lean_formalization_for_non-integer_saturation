import Bridge.Presentation
import Bridge.Distance
set_option maxHeartbeats 400000
namespace CSSHilbert
noncomputable section
open scoped BigOperators
open FractionalDimension
variable {n : ℕ}
local instance localDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Translation involution on binary strings, including the empty string. -/
def bitTranslate (a : Bits n) : Bits n ≃ Bits n where
  toFun x := x+a
  invFun x := x+a
  left_inv x := by simp [← add_assoc, add_assoc x a a]
  right_inv x := by simp [← add_assoc, add_assoc x a a]

theorem character_sum (x : Bits n) :
    (∑ b : Bits n, sign (dot b x)) = if x=0 then (Fintype.card (Bits n) : ℂ) else 0 := by
  classical
  by_cases hx : x=0
  · subst x; simp
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; apply hx; ext i; simpa using (not_exists.mp h i)
    have hx1 : x i = 1 := by
      have ht : ∀ t : ZMod 2, t ≠ 0 → t=1 := by
        intro t ht
        fin_cases t
        · exact (ht rfl).elim
        · rfl
      exact ht _ hi
    have hd : dot (Pi.single i 1) x = 1 := by simp [dot, Pi.single_apply, hx1]
    have he : (∑ b : Bits n, sign (dot (b + (Pi.single i 1 : Bits n)) x)) =
        ∑ b : Bits n, sign (dot b x) :=
      Equiv.sum_comp (bitTranslate (Pi.single i (1 : ZMod 2) : Bits n)) (fun b : Bits n => sign (dot b x))
    change (∑ b, sign (dot (b+Pi.single i 1) x)) = _ at he
    simp only [dot_add_left, hd, sign_add, sign_one, mul_neg_one,
      Finset.sum_neg_distrib] at he
    linear_combination -he / 2

theorem hilbert_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Hilbert n) (x : Bits n) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, PiLp.add_apply, ih]

/-- Computational delta vectors in the producer's actual Hilbert space. -/
def ket (y : Bits n) : Hilbert n := WithLp.toLp 2 (fun x => if x=y then 1 else 0)
@[simp] theorem ket_apply (x y : Bits n) : ket y x = if x=y then 1 else 0 := rfl

theorem ket_expansion (f : Hilbert n) : f = ∑ y : Bits n, f y • ket y := by
  classical
  ext x
  simp [ket, hilbert_sum_apply, PiLp.smul_apply]

/-- Actual matrix coefficient, without any supplied matrix representation. -/
def entry (T : Module.End ℂ (Hilbert n)) (x y : Bits n) : ℂ := T (ket y) x

theorem apply_eq_entries (T : Module.End ℂ (Hilbert n)) (f : Hilbert n) (x : Bits n) :
    T f x = ∑ y, entry T x y * f y := by
  conv_lhs => rw [ket_expansion f, map_sum]
  simp [entry, hilbert_sum_apply, PiLp.smul_apply, mul_comm]

/-- Fourier coefficient on each shifted matrix diagonal. -/
def pauliCoeff (T : Module.End ℂ (Hilbert n)) (a b : Bits n) : ℂ :=
  (Fintype.card (Bits n) : ℂ)⁻¹ * ∑ y, sign (dot b y) * entry T (y+a) y

theorem card_bits_ne_zero : (Fintype.card (Bits n) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- Character inversion on a shifted diagonal. -/
theorem diagonal_inversion (T : Module.End ℂ (Hilbert n)) (a z : Bits n) :
    (∑ b, pauliCoeff T a b * sign (dot b z)) = entry T (z+a) z := by
  classical
  unfold pauliCoeff
  calc
    (∑ b, ((Fintype.card (Bits n) : ℂ)⁻¹ * ∑ y, sign (dot b y) * entry T (y+a) y) * sign (dot b z)) =
        (Fintype.card (Bits n) : ℂ)⁻¹ * ∑ y, (∑ b, sign (dot b (y+z))) * entry T (y+a) y := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [dot_add_right, sign_add]
      ring
    _ = entry T (z+a) z := by
      simp_rw [character_sum]
      have he (y : Bits n) : y+z=0 ↔ y=z := by
        constructor
        · intro h; have := congrArg (fun t => t+z) h; simpa [add_assoc] using this
        · rintro rfl; simp
      simp_rw [he]
      simp [card_bits_ne_zero, mul_assoc]

/-- Every complex endomorphism is a finite sum of the actual X(a)Z(b). -/
theorem pauli_expansion (T : Module.End ℂ (Hilbert n)) :
    T = ∑ a : Bits n, ∑ b : Bits n, pauliCoeff T a b • P a b := by
  classical
  ext f x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hilbert_sum_apply,
    PiLp.smul_apply, smul_eq_mul, P_apply]
  simp_rw [← mul_assoc, ← Finset.sum_mul, diagonal_inversion]
  rw [apply_eq_entries]
  have he := Equiv.sum_comp (bitTranslate x) (fun y => entry T x y * f y)
  change (∑ y, entry T x y * f y) = _
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  change entry T x (a+x) * f (a+x) = entry T ((x+a)+a) (x+a) * f (x+a)
  rw [add_assoc x a a, bits_add_self, add_zero, add_comm a x]

/-- Genuine locality: commute with the physical single-site probes outside R. -/
def OperatorSupported (T : Module.End ℂ (Hilbert n)) (R : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ R → (X (Pi.single i 1)).comp T = T.comp (X (Pi.single i 1)) ∧
    (Z (Pi.single i 1)).comp T = T.comp (Z (Pi.single i 1))

theorem pauli_supported_iff (a b : Bits n) (R : Finset (Fin n)) :
    OperatorSupported (P a b) R ↔ Supported (a,b) R := by
  simp only [OperatorSupported, Supported, X_commutes_P_iff, Z_commutes_P_iff]
  simp [dot, Pi.single_apply, and_comm]

theorem X_ket (c y : Bits n) : X c (ket y) = ket (y+c) := by
  classical
  ext x
  simp only [X_apply, ket_apply]
  have h : x+c=y ↔ x=y+c := by
    constructor <;> intro h <;> have := congrArg (fun t => t+c) h <;>
      simpa [add_assoc] using this
  simp only [h]

theorem Z_ket (c y : Bits n) : Z c (ket y) = sign (dot c y) • ket y := by
  classical
  ext x
  by_cases h : x=y <;> simp [h, PiLp.smul_apply]

theorem entry_X_invariant (T : Module.End ℂ (Hilbert n)) (c : Bits n)
    (h : (X c).comp T = T.comp (X c)) (x y : Bits n) :
    entry T (x+c) (y+c) = entry T x y := by
  have he := congrArg (fun U : Module.End ℂ (Hilbert n) => U (ket (y+c)) x) h
  simpa [entry, X_ket, add_assoc] using he

theorem entry_Z_constraint (T : Module.End ℂ (Hilbert n)) (c : Bits n)
    (h : (Z c).comp T = T.comp (Z c)) (x y : Bits n) :
    sign (dot c x) * entry T x y = sign (dot c y) * entry T x y := by
  have he := congrArg (fun U : Module.End ℂ (Hilbert n) => U (ket y) x) h
  simpa [entry, Z_ket, PiLp.smul_apply] using he

theorem coeff_zero_of_X (T : Module.End ℂ (Hilbert n)) (a b c : Bits n)
    (h : (X c).comp T = T.comp (X c)) (hb : dot b c ≠ 0) :
    pauliCoeff T a b = 0 := by
  have he := Equiv.sum_comp (bitTranslate c)
    (fun y => sign (dot b y) * entry T (y+a) y)
  change (∑ y, sign (dot b (y+c)) * entry T (y+c+a) (y+c)) = _ at he
  have hv (y : Bits n) : entry T (y+c+a) (y+c) = entry T (y+a) y := by
    rw [show y+c+a=(y+a)+c by abel]
    exact entry_X_invariant T c h _ _
  simp only [hv, dot_add_right, sign_add, show sign (dot b c) = -1 from if_neg hb,
    mul_neg_one, neg_mul, Finset.sum_neg_distrib] at he
  have hz : (∑ y, sign (dot b y) * entry T (y+a) y) = 0 := by
    linear_combination -he / 2
  simp [pauliCoeff, hz]

theorem coeff_zero_of_Z (T : Module.End ℂ (Hilbert n)) (a b c : Bits n)
    (h : (Z c).comp T = T.comp (Z c)) (ha : dot c a ≠ 0) :
    pauliCoeff T a b = 0 := by
  have hv (y : Bits n) : entry T (y+a) y = 0 := by
    have he := entry_Z_constraint T c h (y+a) y
    simp only [dot_add_right, sign_add,
      show sign (dot c a) = -1 from if_neg ha, mul_neg_one, neg_mul] at he
    have hz : sign (dot c y) * entry T (y+a) y = 0 := by linear_combination -he / 2
    exact (mul_eq_zero.mp hz).resolve_left (sign_ne_zero _)
  simp [pauliCoeff, hv]

/-- Locality kills every coefficient of a Pauli extending outside R. -/
theorem local_coeff_zero (T : Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (h : OperatorSupported T R) (a b : Bits n) (hp : ¬Supported (a,b) R) :
    pauliCoeff T a b = 0 := by
  classical
  obtain ⟨i,hi,hab⟩ : ∃ i, i ∉ R ∧ ¬(a i=0 ∧ b i=0) := by
    simpa [Supported] using hp
  by_cases ha : a i=0
  · apply coeff_zero_of_X T a b (Pi.single i 1) (h i hi).1
    simpa [dot, Pi.single_apply] using (show b i ≠ 0 from fun hb => hab ⟨ha,hb⟩)
  · apply coeff_zero_of_Z T a b (Pi.single i 1) (h i hi).2
    simpa [dot, Pi.single_apply] using ha

/-- A supported arbitrary endomorphism has an expansion using only supported Paulis. -/
theorem local_pauli_expansion (T : Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (h : OperatorSupported T R) :
    T = ∑ a : Bits n, ∑ b : Bits n,
      if Supported (a,b) R then pauliCoeff T a b • P a b else 0 := by
  classical
  conv_lhs => rw [pauli_expansion T]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hp
  · rfl
  · rw [local_coeff_zero T R h a b hp, zero_smul]
end
end CSSHilbert
