import ErasureConjugation

/-! Genuine computational erasure equals the full supported-Pauli twirl. -/
namespace ActualErasureTwirl
open CSSHilbert ErasureOperators20261016
open scoped BigOperators
noncomputable section
variable {n : ℕ} (R : Finset (Fin n))

lemma extend_translate (x : Bits n) (a : Local R) :
    x+extendBits R a = join R (restrict R x+a) (outside R x) := by
  rw [join_add,join_split]

lemma translate_sum (ρ : Matrix (Bits n) (Bits n) ℂ) (x y : Bits n)
    (h : restrict R x=restrict R y) :
    (∑ a : Local R, ρ (x+extendBits R a) (y+extendBits R a)) =
      partialTrace R ρ (outside R x) (outside R y) := by
  classical
  simp only [extend_translate,← h,partialTrace]
  let e : Local R ≃ Local R := {
    toFun := fun a => restrict R x+a
    invFun := fun a => restrict R x+a
    left_inv := by intro a; simp [← add_assoc,pairing_self_zero]
    right_inv := by intro a; simp [← add_assoc,pairing_self_zero]
  }
  exact Equiv.sum_comp e (fun a => ρ (join R a (outside R x)) (join R a (outside R y)))

lemma twirl_sum_apply (ρ : Matrix (Bits n) (Bits n) ℂ) (x y : Bits n) :
    (∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) x y =
      if restrict R x=restrict R y then (d R : ℂ)*partialTrace R ρ (outside R x) (outside R y) else 0 := by
  classical
  simp only [Matrix.sum_apply,conjugate_apply]
  have hb (a : Local R) :
      (∑ b : Local R,
        (sign (pairing b (restrict R x+a))*sign (pairing b (restrict R y+a)))*
          ρ (x+extendBits R a) (y+extendBits R a)) =
      if restrict R x=restrict R y then
        (d R : ℂ)*ρ (x+extendBits R a) (y+extendBits R a) else 0 := by
    rw [← Finset.sum_mul,character_orthogonality]
    simp only [add_right_cancel_iff,ite_mul,zero_mul]
    rfl
  simp_rw [hb]
  by_cases h : restrict R x=restrict R y
  · simp only [h,ite_true]
    rw [← Finset.mul_sum,translate_sum R ρ x y h]
  · simp [h]

/-- The exact unnormalized matrix identity, derived by finite Walsh-character
orthogonality and actual computational-coordinate reindexing. -/
theorem twirl_sum_eq (ρ : Matrix (Bits n) (Bits n) ℂ) :
    (∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) =
      (d R : ℂ) • (∑ t : Local R, V R t * partialTrace R ρ * (V R t).conjTranspose) := by
  classical
  ext x y
  change ((∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) x y) =
    (d R : ℂ)*((∑ t : Local R, V R t * partialTrace R ρ * (V R t).conjTranspose) x y)
  rw [twirl_sum_apply,reinsert_sum_apply]
  split_ifs <;> simp

/-- Actual partial trace followed by maximally mixed computational reinsertion
is exactly the normalized average of ALL supported signed Pauli conjugations.
No tensor, twirl, code, correctability or recovery certificate is a premise.
All n and all regions, including zero, empty and full, are covered. -/
theorem mixed_reinsertion_eq_pauli_twirl (ρ : Matrix (Bits n) (Bits n) ℂ) :
    (d R : ℂ)⁻¹ • (∑ t : Local R, V R t * partialTrace R ρ * (V R t).conjTranspose) =
      ((d R : ℂ)^2)⁻¹ •
        (∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) := by
  have hscalar : ((d R : ℂ)^2)⁻¹*(d R : ℂ)=(d R : ℂ)⁻¹ := by
    field_simp [d_complex_ne_zero R]
  rw [twirl_sum_eq,smul_smul,hscalar]

end
end ActualErasureTwirl