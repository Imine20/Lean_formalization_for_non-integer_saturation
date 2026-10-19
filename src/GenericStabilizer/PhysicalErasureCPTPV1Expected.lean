import GenericStabilizer.PhysicalErasureCPTPV1

open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion
open ActualErasureTwirl GenericStabilizer GenericStabilizer.CoherentPauliLift
open GenericStabilizer.CoherentRecovery
open scoped BigOperators ComplexOrder
noncomputable section

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C) :
    ∃ ψ : Hilbert n, ψ ∈ codeSpace L ∧ ‖ψ‖ = 1 :=
  exists_unit_code_vector L

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    {R : Finset (Fin n)} (e f : Error R) (hef : e.val + f.val ∈ C.stabilizer) :
    ∃ c : ℂ, star c * c = 1 ∧
      star (errorOperator e) * errorOperator f * projector L = c • projector L :=
  related_error_action_unit L e f hef

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (R : Finset (Fin n)) (hc : C.Correctable R) :
    (∑ a, (erasureRecoveryKraus L R a).conjTranspose * erasureRecoveryKraus L R a) = 1 :=
  erasureRecoveryKraus_complete L R hc

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (R : Finset (Fin n)) (hc : C.Correctable R) (ρ : Mat (n := n))
    (hρ : matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ) :
    krausMap (erasureRecoveryKraus L R) (partialTrace R ρ) = ρ :=
  erasureRecovery_corrects L R hc ρ hρ

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (R : Finset (Fin n)) (hc : C.Correctable R)
    (τ : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ) :
    Matrix.trace (krausMap (erasureRecoveryKraus L R) τ) = Matrix.trace τ :=
  erasureRecovery_trace L R hc τ

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (R : Finset (Fin n)) {γ : Type*} [Fintype γ]
    (τ : Matrix (ActualErasureTwirl.Complement R × γ) (ActualErasureTwirl.Complement R × γ) ℂ) (hτ : τ.PosSemidef) :
    (amplifiedMap (erasureRecoveryKraus L R) τ).PosSemidef :=
  erasureRecovery_completely_positive L R τ hτ

example {n : ℕ} (H : PhysicalPauliSubgroup n) (R : Finset (Fin n)) :
    H.binaryCode.Correctable R ↔
      ∃ D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ,
        OperationalErasure.AbstractCPTP.IsCPTP D ∧
        ∀ ρ : Mat (n := n), ρ.PosSemidef → Matrix.trace ρ = 1 →
          matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
          D (partialTrace R ρ) = ρ :=
  actual_H_abstract_cptp_erasure_iff H R

example (H : PhysicalPauliSubgroup 0) (R : Finset (Fin 0)) :
    H.binaryCode.Correctable R ↔
      ∃ D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits 0) (Bits 0) ℂ,
        OperationalErasure.AbstractCPTP.IsCPTP D ∧
        ∀ ρ : Mat (n := 0), ρ.PosSemidef → Matrix.trace ρ = 1 →
          matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
          D (partialTrace R ρ) = ρ :=
  actual_H_abstract_cptp_erasure_iff H R

#print axioms GenericStabilizer.CoherentRecovery.exists_unit_code_vector
#print axioms GenericStabilizer.CoherentRecovery.related_error_action_unit
#print axioms GenericStabilizer.CoherentRecovery.different_error_sandwich_zero
#print axioms GenericStabilizer.CoherentRecovery.sectorProjection_pair_zero
#print axioms GenericStabilizer.CoherentRecovery.recoveryKraus_complete
#print axioms GenericStabilizer.CoherentRecovery.erasureRecoveryKraus_complete
#print axioms GenericStabilizer.CoherentRecovery.erasureRecovery_corrects
#print axioms GenericStabilizer.CoherentRecovery.erasureRecovery_trace
#print axioms GenericStabilizer.CoherentRecovery.erasureRecovery_completely_positive
#print axioms GenericStabilizer.CoherentRecovery.erasureRecovery_isCPTP
#print axioms GenericStabilizer.CoherentRecovery.actual_H_erasure_recovery
#print axioms GenericStabilizer.CoherentRecovery.actual_H_abstract_cptp_erasure_iff
end
