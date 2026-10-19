import OperationalErasure.ActualNecessity

/-! SOURCE ONLY. The manuscript's operational erasure iff for the original
finite CSS matrices, using arbitrary finite rectangular Kraus decoders and
PSD trace-one code states. Complete positivity follows from the genuine finite
Kraus formula for every finite ancilla; it is not a supplied certificate. -/
namespace OperationalErasure
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open scoped BigOperators
open scoped ComplexOrder
noncomputable section

/-- Actual operational erasure correctability is equivalent to actual binary
correctability. There is no row-independence, positive-n, logical-dimension,
canonical-decoder, scalar-compression, KL or normalization premise. -/
theorem css_operational_erasure_iff {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∃ k : ℕ, ∃ K : Fin k → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ,
      (∑ a, (K a).conjTranspose * K a) = 1 ∧
      (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
          ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        krausMap K (partialTrace R ρ) = ρ) := by
  classical
  constructor
  · intro hcorrect
    obtain ⟨K, hK, hrec⟩ := CSSRectangularRecovery.actual_css_erasure_recovery HX HZ orth R hcorrect
    let I := (Sector (CSSMatrices.toBinaryStabilizer HX HZ orth) R ⊕ Bits n) × Local R
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    refine ⟨Fintype.card I, fun a => K (e.symm a), ?_, ?_⟩
    · calc
        (∑ a, (K (e.symm a)).conjTranspose * K (e.symm a)) =
            ∑ a : I, (K a).conjTranspose * K a := Equiv.sum_comp e.symm (fun a : I => (K a).conjTranspose * K a)
        _ = 1 := hK
    · intro ρ hpos htrace hρ
      calc
        krausMap (fun a => K (e.symm a)) (partialTrace R ρ) = krausMap K (partialTrace R ρ) := by
          unfold krausMap
          exact Equiv.sum_comp e.symm (fun a : I => K a * partialTrace R ρ * (K a).conjTranspose)
        _ = ρ := hrec ρ hρ
  · rintro ⟨k, K, hcomplete, hstates⟩
    exact arbitrary_finiteKraus_density_decoder_implies_correctable
      (CSSMatrices.toBinaryStabilizer HX HZ orth)
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)
      (matrix_orthogonality HX HZ orth)
      (CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth) R K hstates

end
end OperationalErasure
