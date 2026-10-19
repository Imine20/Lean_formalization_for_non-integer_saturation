import GenericStabilizer.PauliTraceDimensionV1

/-! SOURCE_NOT_COMPILED. Actual generic dimension, including encoded k=0. -/
namespace GenericStabilizer.DimensionExpected
open CSSHilbert FractionalDimension
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

example (a b : Bits n) : LinearMap.trace ℂ (Hilbert n) (P a b) =
    if a = 0 then (if b = 0 then (Fintype.card (Bits n) : ℂ) else 0) else 0 := by
  exact GenericStabilizer.trace_P a b

example (L : GenericStabilizer.CoherentPauliLift C) (s : C.stabilizer) (hs : s ≠ 0) :
    LinearMap.trace ℂ (Hilbert n) (L.op s) = 0 := by
  exact GenericStabilizer.CoherentPauliLift.trace_op_ne_zero L s hs

example (L : GenericStabilizer.CoherentPauliLift C) :
    Fintype.card C.stabilizer *
      Module.finrank ℂ (GenericStabilizer.CoherentPauliLift.codeSpace L) =
      Fintype.card (Bits n) := by
  exact GenericStabilizer.CoherentPauliLift.stabilizer_card_mul_dimension L

example (L : GenericStabilizer.CoherentPauliLift C) :
    Module.finrank ℂ (GenericStabilizer.CoherentPauliLift.codeSpace L) =
      2 ^ C.encodedQubits := by
  exact GenericStabilizer.CoherentPauliLift.physical_dimension_pow L

example (H : GenericStabilizer.PhysicalPauliSubgroup n) :
    Module.finrank ℂ (GenericStabilizer.CoherentPauliLift.codeSpace H.coherentLift) =
      2 ^ H.binaryCode.encodedQubits := by
  exact GenericStabilizer.PhysicalPauliSubgroup.physical_dimension_pow H

#print axioms GenericStabilizer.trace_P
#print axioms GenericStabilizer.CoherentPauliLift.trace_op_ne_zero
#print axioms GenericStabilizer.CoherentPauliLift.stabilizer_card_mul_dimension
#print axioms GenericStabilizer.CoherentPauliLift.physical_dimension_pow
#print axioms GenericStabilizer.PhysicalPauliSubgroup.physical_dimension_pow
end
end GenericStabilizer.DimensionExpected
