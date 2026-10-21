import GenericStabilizer.PhysicalPauliExtractionV1
import Mathlib.LinearAlgebra.Trace

/-! SOURCE_NOT_COMPILED. Actual generic stabilizer Hilbert dimension via the
literal computational Pauli trace and the already derived finite average.
No dimension or projector-trace certificate is an input. k=0 and n=0 are retained. -/
namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem trace_P (a b : Bits n) :
    LinearMap.trace ℂ (Hilbert n) (P a b) =
      if a = 0 then (if b = 0 then (Fintype.card (Bits n) : ℂ) else 0) else 0 := by
  classical
  have ht : LinearMap.trace ℂ (Hilbert n) (P a b) =
      ∑ x : Bits n, sign (dot b (x+a)) * (if x+a=x then (1 : ℂ) else 0) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Bits n) ℂ).toBasis]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro x _
    simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, P_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [ht]
  by_cases ha : a = 0
  · subst a
    simp only [add_zero, if_true, mul_one]
    simpa only [dot_comm] using character_sum b
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro x _
    have hx : x+a ≠ x := by
      intro h
      exact ha (add_left_cancel (h.trans (add_zero x).symm))
    simp only [if_neg hx, mul_zero]

namespace CoherentPauliLift
variable {C : BinaryStabilizer n} (L : CoherentPauliLift C)

theorem trace_op_ne_zero (s : C.stabilizer) (hs : s ≠ 0) :
    LinearMap.trace ℂ (Hilbert n) (L.op s) = 0 := by
  obtain ⟨k, hk⟩ := L.phased s
  rw [hk, map_smul, trace_P]
  by_cases ha : s.val.1 = 0
  · by_cases hb : s.val.2 = 0
    · exact False.elim (hs (Subtype.ext (Prod.ext ha hb)))
    · simp only [if_pos ha, if_neg hb, smul_zero]
  · simp only [if_neg ha, smul_zero]

/-- An integer identity for the actual fixed-space dimension, before any exponent arithmetic. -/
theorem stabilizer_card_mul_dimension :
    Fintype.card C.stabilizer * Module.finrank ℂ (codeSpace L) =
      Fintype.card (Bits n) := by
  classical
  have hproj : LinearMap.IsProj (codeSpace L) (projector L) :=
    ⟨projector_mem L, fun f hf => projector_on_code L ⟨f, hf⟩⟩
  have hsum : (∑ s : C.stabilizer, LinearMap.trace ℂ (Hilbert n) (L.op s)) =
      (Fintype.card (Bits n) : ℂ) := by
    calc
      (∑ s : C.stabilizer, LinearMap.trace ℂ (Hilbert n) (L.op s)) =
          LinearMap.trace ℂ (Hilbert n) (L.op 0) := by
        apply Finset.sum_eq_single 0
        · intro s _ hs
          exact trace_op_ne_zero L s hs
        · simp
      _ = (Fintype.card (Bits n) : ℂ) := by
        rw [L.map_zero, LinearMap.trace_one]
        simp only [Hilbert, finrank_euclideanSpace]
  have hd : (Module.finrank ℂ (codeSpace L) : ℂ) =
      (Fintype.card C.stabilizer : ℂ)⁻¹ * (Fintype.card (Bits n) : ℂ) := by
    calc
      (Module.finrank ℂ (codeSpace L) : ℂ) =
          LinearMap.trace ℂ (Hilbert n) (projector L) := hproj.trace.symm
      _ = LinearMap.trace ℂ (Hilbert n) (average L) :=
        congrArg (LinearMap.trace ℂ (Hilbert n)) (average_eq_projector L).symm
      _ = _ := by simp only [average, map_smul, map_sum, hsum, smul_eq_mul]
  have hc : (Fintype.card C.stabilizer : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card C.stabilizer : ℂ) *
      (Module.finrank ℂ (codeSpace L) : ℂ) = (Fintype.card (Bits n) : ℂ) := by
    rw [hd, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact_mod_cast hm

/-- Actual complex Hilbert dimension equals 2^(n-rankS), also for maximal isotropic S. -/
theorem physical_dimension_pow : Module.finrank ℂ (codeSpace L) = 2 ^ C.encodedQubits := by
  have hcard : Fintype.card C.stabilizer = 2 ^ Module.finrank F2 C.stabilizer := by
    simpa only [F2, ZMod.card] using
      (Module.card_eq_pow_finrank (K := F2) (V := C.stabilizer))
  have hbits : Fintype.card (Bits n) = 2 ^ n := by
    simp only [Bits, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  apply mul_left_cancel₀ (pow_ne_zero (Module.finrank F2 C.stabilizer)
    (by norm_num : (2 : ℕ) ≠ 0))
  calc
    2 ^ Module.finrank F2 C.stabilizer * Module.finrank ℂ (codeSpace L) = 2 ^ n := by
      simpa only [hcard, hbits] using stabilizer_card_mul_dimension L
    _ = 2 ^ Module.finrank F2 C.stabilizer * 2 ^ C.encodedQubits := by
      rw [← pow_add, add_comm (Module.finrank F2 C.stabilizer), C.encodedQubits_add_rank]

end CoherentPauliLift

/-- Every actual physical Pauli subgroup has the derived rank/dimension identity. -/
theorem PhysicalPauliSubgroup.physical_dimension_pow (H : PhysicalPauliSubgroup n) :
    Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) =
      2 ^ H.binaryCode.encodedQubits :=
  CoherentPauliLift.physical_dimension_pow H.coherentLift

end
end GenericStabilizer
