import GenericStabilizer.PauliCompressionDistanceV1

/-! Literal SOURCE-only types. No actual compiler or axiom result is asserted. -/
open GenericStabilizer CSSHilbert FractionalDimension
open GenericStabilizer.CoherentPauliLift
noncomputable section

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C) :
    LinearMap.trace ℂ (Hilbert n) (projector L) ≠ 0 :=
  trace_projector_ne_zero L

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (p : Pauli n) (hp : C.Logical p) :
    ¬ ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L :=
  logical_sandwich_nonscalar L p hp

example {n : ℕ} (H : PhysicalPauliSubgroup n) (R : Finset (Fin n)) :
    H.binaryCode.Correctable R ↔ ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, sandwich H.coherentLift T = c • projector H.coherentLift :=
  H.correctable_iff_all_local_sandwich_scalar R

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C) (d : ℕ) :
    C.DistanceAtLeast d ↔ ∀ p : Pauli n, pauliWeight p < d →
      ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L :=
  distanceAtLeast_iff_detectable L d

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (hk : C.encodedQubits = 0) : ordinaryDistance L = ⊤ :=
  (ordinaryDistance_eq_top_iff_encodedQubits_zero L).mpr hk

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (hk : 0 < C.encodedQubits) :
    ∃ p : Pauli n, C.Logical p ∧ ordinaryDistance L = (pauliWeight p : WithTop ℕ) ∧
      0 < pauliWeight p ∧ ∀ q : Pauli n, C.Logical q → pauliWeight p ≤ pauliWeight q :=
  ordinaryDistance_attained_of_encodedQubits_pos L hk

example (H : PhysicalPauliSubgroup 0) : ordinaryDistance H.coherentLift = ⊤ :=
  H.ordinaryDistance_zero_qubits

#print axioms GenericStabilizer.P_commute_of_symplectic_zero
#print axioms GenericStabilizer.P_anticommute_of_symplectic_ne_zero
#print axioms GenericStabilizer.CoherentPauliLift.trace_projector_ne_zero
#print axioms GenericStabilizer.CoherentPauliLift.logical_sandwich_nonscalar
#print axioms GenericStabilizer.CoherentPauliLift.pauli_sandwich_scalar_iff
#print axioms GenericStabilizer.PhysicalPauliSubgroup.correctable_iff_all_local_sandwich_scalar
#print axioms GenericStabilizer.CoherentPauliLift.distanceAtLeast_iff_detectable
#print axioms GenericStabilizer.CoherentPauliLift.ordinaryDistance_eq_top_iff_encodedQubits_zero
#print axioms GenericStabilizer.CoherentPauliLift.ordinaryDistance_attained_of_encodedQubits_pos
#print axioms GenericStabilizer.PhysicalPauliSubgroup.ordinaryDistance_zero_qubits
end