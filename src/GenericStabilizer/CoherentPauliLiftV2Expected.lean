import GenericStabilizer.CoherentPauliLiftV2

/-! SOURCE_NOT_COMPILED. Five handwritten literal types and five named axiom targets.
This checks the first generic lift/averaging stage, not the eventual dimension,
ordinary-distance or operational-erasure equivalence. -/
namespace GenericStabilizer.Expected
open CSSHilbert FractionalDimension
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n}

example (p q : Pauli n) (z w : ℂ) (hz : z ≠ 0)
    (h : z • P p.1 p.2 = w • P q.1 q.2) : p = q ∧ z = w := by
  exact GenericStabilizer.phased_pauli_label_unique p q z w hz h

example (L : GenericStabilizer.CoherentPauliLift C) : Function.Injective L.op := by
  exact GenericStabilizer.CoherentPauliLift.op_injective L

example (L : GenericStabilizer.CoherentPauliLift C) :
    GenericStabilizer.CoherentPauliLift.average L *
      GenericStabilizer.CoherentPauliLift.average L =
      GenericStabilizer.CoherentPauliLift.average L := by
  exact GenericStabilizer.CoherentPauliLift.average_sq L

example (L : GenericStabilizer.CoherentPauliLift C) :
    GenericStabilizer.CoherentPauliLift.average L =
      GenericStabilizer.CoherentPauliLift.projector L := by
  exact GenericStabilizer.CoherentPauliLift.average_eq_projector L

example (L : GenericStabilizer.CoherentPauliLift C) :
    LinearMap.range (GenericStabilizer.CoherentPauliLift.average L) =
      GenericStabilizer.CoherentPauliLift.codeSpace L := by
  exact GenericStabilizer.CoherentPauliLift.average_range_eq L

#print axioms GenericStabilizer.phased_pauli_label_unique
#print axioms GenericStabilizer.CoherentPauliLift.op_injective
#print axioms GenericStabilizer.CoherentPauliLift.average_sq
#print axioms GenericStabilizer.CoherentPauliLift.average_eq_projector
#print axioms GenericStabilizer.CoherentPauliLift.average_range_eq
end
end GenericStabilizer.Expected
