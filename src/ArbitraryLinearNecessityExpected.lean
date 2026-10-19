import OperationalErasure.ArbitraryLinearNecessity
open scoped ComplexOrder

/-! SOURCE ONLY handwritten literal types. No compiler or axiom result claimed. -/
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open OperationalErasure OperationalErasure.ArbitraryLinearNecessity
noncomputable section

example {n : ℕ} (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ) :
    (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ →
      D (partialTrace R ρ) = ρ) ↔
    RecoversSupported R (matrixEquiv (codeProjection CX CZ)) D :=
  actual_linear_density_iff_all_supported CX CZ R D

example {n : ℕ} (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ →
      D (partialTrace R ρ) = ρ) : C.Correctable R :=
  arbitrary_linear_density_decoder_implies_correctable C CX CZ horth hs R D hstates

example {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
        ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
      D (partialTrace R ρ) = ρ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R :=
  actual_css_arbitrary_linear_density_decoder_implies_correctable HX HZ orth R D hstates

#print axioms OperationalErasure.ArbitraryLinearNecessity.actual_linear_density_iff_all_supported
#print axioms OperationalErasure.ArbitraryLinearNecessity.arbitrary_linear_density_decoder_implies_correctable
#print axioms OperationalErasure.ArbitraryLinearNecessity.actual_css_arbitrary_linear_density_decoder_implies_correctable
