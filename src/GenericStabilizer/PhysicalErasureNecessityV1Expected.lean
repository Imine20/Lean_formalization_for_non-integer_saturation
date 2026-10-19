import GenericStabilizer.PhysicalErasureNecessityV1

open GenericStabilizer GenericStabilizer.CoherentPauliLift
open GenericStabilizer.OperationalNecessity
open CSSHilbert FractionalDimension CSSErrorSectors OperationalErasure ActualErasureTwirl
open scoped BigOperators ComplexOrder
noncomputable section

example {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)
    (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ) :
    (∀ ρ : Matrix (Bits n) (Bits n) ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ →
      D (partialTrace R ρ) = ρ) ↔ RecoversSupported R (matrixEquiv (projector L)) D :=
  actual_density_iff_all_supported L R D

example {n : ℕ} (H : PhysicalPauliSubgroup n) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
      D (partialTrace R ρ) = ρ) : H.binaryCode.Correctable R :=
  actual_H_arbitrary_linear_density_decoder_implies_correctable H R D hstates

example {n : ℕ} (H : PhysicalPauliSubgroup n) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hD : OperationalErasure.AbstractCPTP.IsCPTP D)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
      D (partialTrace R ρ) = ρ) : H.binaryCode.Correctable R :=
  actual_H_abstract_cptp_density_decoder_implies_correctable H R D hD hstates

example (H : PhysicalPauliSubgroup 0) (R : Finset (Fin 0))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits 0) (Bits 0) ℂ)
    (hstates : ∀ ρ : Matrix (Bits 0) (Bits 0) ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
      D (partialTrace R ρ) = ρ) : H.binaryCode.Correctable R :=
  actual_H_arbitrary_linear_density_decoder_implies_correctable H R D hstates

#print axioms GenericStabilizer.OperationalNecessity.actual_density_iff_all_supported
#print axioms GenericStabilizer.OperationalNecessity.arbitrary_linear_density_decoder_implies_correctable
#print axioms GenericStabilizer.OperationalNecessity.actual_H_arbitrary_linear_density_decoder_implies_correctable
#print axioms GenericStabilizer.OperationalNecessity.actual_H_abstract_cptp_density_decoder_implies_correctable
end