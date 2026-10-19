import OperationalErasure.AbstractCPTPIff

/-! SOURCE ONLY literal interfaces; no compiler or axiom results asserted. -/
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open OperationalErasure.AbstractCPTP
open scoped ComplexOrder
noncomputable section

example {α β : Type*} [Fintype α] [Fintype β]
    (D : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (hD : IsCPTP D)
    (τ : Matrix α α ℂ) : Matrix.trace (D τ) = Matrix.trace τ :=
  hD.1 τ

example {α β : Type*} [Fintype α] [Fintype β]
    (D : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (hD : IsCPTP D)
    (m : ℕ) (ρ : Matrix (α × Fin m) (α × Fin m) ℂ) (hρ : ρ.PosSemidef) :
    (blockAmplify D m ρ).PosSemidef :=
  hD.2 m ρ hρ

example {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∃ D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ]
        Matrix (Bits n) (Bits n) ℂ,
      IsCPTP D ∧
      (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
          ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        D (partialTrace R ρ) = ρ) :=
  css_abstract_cptp_erasure_iff HX HZ orth R

#print axioms OperationalErasure.AbstractCPTP.blockAmplify_krausLinearMap
#print axioms OperationalErasure.AbstractCPTP.finiteKraus_isCPTP
#print axioms OperationalErasure.AbstractCPTP.css_abstract_cptp_erasure_iff
