import RectangularKrausComposition
import CSSPauliRecovery
import ErasureTwirl

/-! Actual CPTP recovery from the retained computational Hilbert space after
partial trace, for arbitrary binary-correctable regions of the same CSS code.
No supplied recovery, KL decomposition, syndrome or twirl certificate is used. -/
namespace CSSRectangularRecovery
noncomputable section
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion
open ActualErasureTwirl ErasureOperators20261016
open scoped BigOperators ComplexOrder
variable {n : ℕ}

/-- Literal rectangular recovery Kraus operators K_s V_t / sqrt(d). -/
def erasureRecoveryKraus (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ) (R : Finset (Fin n)) :
    (Sector C R ⊕ Bits n) × Local R → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ :=
  composeKraus (recoveryKraus C CX CZ horth R) (V R) (dimensionScale (d R))

/-- Completeness is on the ENTIRE retained input space. -/
theorem erasureRecoveryKraus_complete (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    (∑ a, (erasureRecoveryKraus C CX CZ horth R a).conjTranspose *
      erasureRecoveryKraus C CX CZ horth R a) = 1 := by
  classical
  exact composeKraus_complete _ _ _ (recoveryKraus_complete C CX CZ horth hs R hcorrect)
    (V_star_mul_self R) (dimensionScale_normalizes (d R) (d_pos R))

/-- Genuine trace preservation for arbitrary matrices on the retained subsystem. -/
theorem erasureRecovery_trace (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (τ : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ) :
    Matrix.trace (krausMap (erasureRecoveryKraus C CX CZ horth R) τ) = Matrix.trace τ :=
  krausMap_trace _ (erasureRecoveryKraus_complete C CX CZ horth hs R hcorrect) τ

/-- Actual finite-ancilla complete positivity of the rectangular recovery map. -/
theorem erasureRecovery_completely_positive (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (R : Finset (Fin n)) {γ : Type*} [Fintype γ]
    (τ : Matrix (ActualErasureTwirl.Complement R × γ) (ActualErasureTwirl.Complement R × γ) ℂ) (hτ : τ.PosSemidef) :
    (amplifiedMap (erasureRecoveryKraus C CX CZ horth R) τ).PosSemidef :=
  krausMap_completely_positive _ _ hτ

lemma extended_pauli_supported (R : Finset (Fin n)) (a b : Local R) :
    Supported (extendBits R a,extendBits R b) R := by
  intro i hi
  simp [extendBits,join,hi]

lemma recover_local_pauli (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (a b : Local R) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ) :
    krausMap (recoveryKraus C CX CZ horth R) (U R a b * ρ * (U R a b).conjTranspose) = ρ :=
  recovery_all_supported_paulis C CX CZ horth hs R hcorrect
    ⟨(extendBits R a,extendBits R b),extended_pauli_supported R a b⟩ ρ hρ

lemma recover_pauli_twirl (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ) :
    krausMap (recoveryKraus C CX CZ horth R)
      (((d R : ℂ)^2)⁻¹ • ∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) = ρ := by
  classical
  change (krausLinearMap (recoveryKraus C CX CZ horth R)) _ = _
  rw [map_smul,map_sum]
  simp_rw [map_sum]
  simp_rw [show ∀ a b : Local R,
      (krausLinearMap (recoveryKraus C CX CZ horth R))
        (U R a b * ρ * (U R a b).conjTranspose) = ρ from
      fun a b => recover_local_pauli C CX CZ horth hs R hcorrect a b ρ hρ]
  simp only [Finset.sum_const,Finset.card_univ]
  ext x y
  simp only [Matrix.smul_apply]
  simp only [smul_eq_mul,nsmul_eq_mul]
  change ((d R : ℂ)^2)⁻¹ * ((d R : ℂ)*((d R : ℂ)*ρ x y)) = ρ x y
  field_simp [d_complex_ne_zero R]

/-- ACTUAL recovery after computational partial trace. The single constructed
rectangular CPTP map restores EVERY complex matrix supported on the original
CSS code, hence every code-supported density matrix. -/
theorem erasureRecovery_corrects (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ) :
    krausMap (erasureRecoveryKraus C CX CZ horth R) (partialTrace R ρ) = ρ := by
  calc
    _ = (dimensionScale (d R)*star (dimensionScale (d R))) •
        krausMap (recoveryKraus C CX CZ horth R)
          (krausMap (V R) (partialTrace R ρ)) := composeKraus_channel _ _ _ _
    _ = krausMap (recoveryKraus C CX CZ horth R)
        ((d R : ℂ)⁻¹ • ∑ t : Local R, V R t * partialTrace R ρ * (V R t).conjTranspose) := by
      rw [dimensionScale_square (d R) (d_pos R)]
      exact (map_smul (krausLinearMap (recoveryKraus C CX CZ horth R)) _ _).symm
    _ = krausMap (recoveryKraus C CX CZ horth R)
        (((d R : ℂ)^2)⁻¹ • ∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) :=
      congrArg (krausMap (recoveryKraus C CX CZ horth R))
        (mixed_reinsertion_eq_pauli_twirl R ρ)
    _ = ρ := recover_pauli_twirl C CX CZ horth hs R hcorrect ρ hρ

/-- Actual original finite CSS matrices, with one rectangular recovery family
chosen BEFORE all inputs. No row independence, positive n or logical qubit
premise is present. -/
theorem actual_css_erasure_recovery {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n))
    (hcorrect : (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R) :
    ∃ K : (Sector (CSSMatrices.toBinaryStabilizer HX HZ orth) R ⊕ Bits n) × Local R →
        Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ,
      (∑ a, (K a).conjTranspose*K a = 1) ∧
      (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ))*ρ*
          matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        krausMap K (partialTrace R ρ) = ρ) := by
  let C := CSSMatrices.toBinaryStabilizer HX HZ orth
  let CX := CSSDistance.rowSpace HX
  let CZ := CSSDistance.rowSpace HZ
  have ho : CX ≤ perp CZ := matrix_orthogonality HX HZ orth
  have hs : C.stabilizer = CX.prod CZ := CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth
  exact ⟨erasureRecoveryKraus C CX CZ ho R,
    erasureRecoveryKraus_complete C CX CZ ho hs R hcorrect,
    fun ρ hρ => erasureRecovery_corrects C CX CZ ho hs R hcorrect ρ hρ⟩

/-- The EXISTING ordinary-Pauli lower-distance theorem discharges the genuine
correctability input for every smaller erased region. No decoder certificate
or equality between a lower bound and the minimum distance is assumed. -/
theorem erasureRecovery_corrects_of_card_lt_distanceAtLeast (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (D : ℕ) (hd : C.DistanceAtLeast D)
    (R : Finset (Fin n)) (hR : R.card<D) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ) :
    krausMap (erasureRecoveryKraus C CX CZ horth R) (partialTrace R ρ) = ρ :=
  erasureRecovery_corrects C CX CZ horth hs R
    (C.correctable_of_card_lt_distance D hd R hR) ρ hρ

end
end CSSRectangularRecovery
