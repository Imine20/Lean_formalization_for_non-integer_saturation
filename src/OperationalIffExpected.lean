import OperationalErasure.OperationalIff

open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open OperationalErasure
open scoped BigOperators
open scoped ComplexOrder

example {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∃ k : ℕ, ∃ K : Fin k → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ,
      (∑ a, (K a).conjTranspose * K a) = 1 ∧
      (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
          ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        krausMap K (partialTrace R ρ) = ρ) :=
  css_operational_erasure_iff HX HZ orth R

#print axioms OperationalErasure.css_operational_erasure_iff
#print axioms OperationalErasure.arbitrary_finiteKraus_density_decoder_implies_correctable
#print axioms OperationalErasure.actual_finiteKraus_density_iff_all_supported
#print axioms OperationalErasure.scalar_on_projection_of_commutes
