import CSSSectorQuotient

/-! A genuine full-input CPTP correction map for every supported Pauli error.
The hypotheses are only CSS row orthogonality and actual binary correctability.
The erasure/Pauli-twirl bridge is a separate theorem, not asserted here. -/
namespace CSSErrorSectors
noncomputable section
open CSSHilbert FractionalDimension CSSRecoveryCompletion
open scoped BigOperators ComplexOrder
variable {n : ℕ}

lemma correction_error_same (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (e : Error R) :
    sectorCorrection C CX CZ R (sectorOf C R e) * errorOperator e * codeProjection CX CZ =
      errorPhase (representative C R (sectorOf C R e)) e • codeProjection CX CZ := by
  have h := related_error_action C CX CZ hs _ e (representative_related C R e)
  calc
    _ = codeProjection CX CZ * (star (errorOperator (representative C R (sectorOf C R e))) *
        errorOperator e * codeProjection CX CZ) := by simp only [sectorCorrection, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, codeProjection_sq]

lemma correction_error_different (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R)
    (s : Sector C R) (hsne : s ≠ sectorOf C R e) :
    sectorCorrection C CX CZ R s * errorOperator e * codeProjection CX CZ = 0 := by
  apply different_error_sandwich_zero C CX CZ hs R hcorrect
  intro hh
  exact hsne (by simpa using (sectorOf_eq_iff C R _ _).mpr hh)

lemma conjugation_insert_projection (A ρ : Op (n := n))
    (CX CZ : Submodule (ZMod 2) (Bits n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    A * ρ * star A = (A * codeProjection CX CZ) * ρ * star (A * codeProjection CX CZ) := by
  rw [star_mul, codeProjection_self]
  calc
    _ = A * (codeProjection CX CZ * ρ * codeProjection CX CZ) * star A := by rw [hρ]
    _ = _ := by simp only [mul_assoc]

lemma correction_term_same (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (e : Error R) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    sectorCorrection C CX CZ R (sectorOf C R e) *
      (errorOperator e * ρ * star (errorOperator e)) *
      star (sectorCorrection C CX CZ R (sectorOf C R e)) = ρ := by
  calc
    _ = (sectorCorrection C CX CZ R (sectorOf C R e) * errorOperator e) * ρ *
        star (sectorCorrection C CX CZ R (sectorOf C R e) * errorOperator e) := by
      simp only [star_mul, mul_assoc]
    _ = _ := conjugation_insert_projection _ _ CX CZ hρ
    _ = ρ := by
      rw [correction_error_same C CX CZ hs R e]
      simp only [star_smul, errorPhase_star, codeProjection_self, smul_mul_assoc,
        mul_smul_comm, smul_smul, errorPhase_sq, one_smul, hρ]

lemma correction_term_different (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R)
    (s : Sector C R) (hsne : s ≠ sectorOf C R e) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    sectorCorrection C CX CZ R s * (errorOperator e * ρ * star (errorOperator e)) *
      star (sectorCorrection C CX CZ R s) = 0 := by
  calc
    _ = (sectorCorrection C CX CZ R s * errorOperator e) * ρ *
        star (sectorCorrection C CX CZ R s * errorOperator e) := by
      simp only [star_mul, mul_assoc]
    _ = _ := conjugation_insert_projection _ _ CX CZ hρ
    _ = 0 := by rw [correction_error_different C CX CZ hs R hcorrect e s hsne,
      zero_mul, zero_mul]

lemma correction_sum_recovers (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    (∑ s : Sector C R, sectorCorrection C CX CZ R s *
      (errorOperator e * ρ * star (errorOperator e)) * star (sectorCorrection C CX CZ R s)) = ρ := by
  classical
  rw [Finset.sum_eq_single (sectorOf C R e)]
  · exact correction_term_same C CX CZ hs R e ρ hρ
  · intro s _ hsne
    exact correction_term_different C CX CZ hs R hcorrect e s hsne ρ hρ
  · simp

lemma sectorProjection_error_same (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (e : Error R) :
    sectorProjection C CX CZ R (sectorOf C R e) * errorOperator e * codeProjection CX CZ =
      errorOperator e * codeProjection CX CZ := by
  rw [sectorProjection, errorImage_related C CX CZ hs _ e (representative_related C R e)]
  calc
    _ = errorOperator e * codeProjection CX CZ *
        (star (errorOperator e) * errorOperator e) * codeProjection CX CZ := by
      simp only [errorImage, mul_assoc]
    _ = _ := by simp only [errorOperator_star_mul, mul_one, mul_assoc, codeProjection_sq]

lemma sectorProjection_error_different (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R)
    (s : Sector C R) (hsne : s ≠ sectorOf C R e) :
    sectorProjection C CX CZ R s * errorOperator e * codeProjection CX CZ = 0 := by
  calc
    _ = errorOperator (representative C R s) *
        (sectorCorrection C CX CZ R s * errorOperator e * codeProjection CX CZ) := by
      simp only [sectorProjection, errorImage, sectorCorrection, mul_assoc]
    _ = 0 := by rw [correction_error_different C CX CZ hs R hcorrect e s hsne, mul_zero]

lemma sectorProjection_sum_error (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R) :
    (∑ s : Sector C R, sectorProjection C CX CZ R s) * errorOperator e * codeProjection CX CZ =
      errorOperator e * codeProjection CX CZ := by
  classical
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single (sectorOf C R e)]
  · exact sectorProjection_error_same C CX CZ hs R e
  · intro s _ hsne
    exact sectorProjection_error_different C CX CZ hs R hcorrect e s hsne
  · simp

/-- Matrices of the actual finite error-image projections. -/
def sectorMatrices (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (s : Sector C R) : Mat (n := n) := matrixEquiv (sectorProjection C CX CZ R s)

def correctionMatrices (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (s : Sector C R) : Mat (n := n) := matrixEquiv (sectorCorrection C CX CZ R s)

/-- Actual full-input Kraus family, including reset on the error-span complement. -/
def recoveryKraus (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ) (R : Finset (Fin n)) :
    Sector C R ⊕ Bits n → Mat (n := n) :=
  completedKraus (sectorMatrices C CX CZ R) (correctionMatrices C CX CZ R)
    (fun x => codeUnitVector CX CZ horth x)

lemma sectorMatrices_self (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    (sectorMatrices C CX CZ R s).conjTranspose = sectorMatrices C CX CZ R s := by
  rw [sectorMatrices, ← matrixEquiv_star, sectorProjection_self]

lemma sectorMatrices_sq (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    sectorMatrices C CX CZ R s * sectorMatrices C CX CZ R s = sectorMatrices C CX CZ R s := by
  rw [sectorMatrices, ← matrixEquiv_mul, sectorProjection_sq]

lemma sectorMatrices_pair_zero (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (s t : Sector C R) (hst : s ≠ t) :
    sectorMatrices C CX CZ R s * sectorMatrices C CX CZ R t = 0 := by
  rw [sectorMatrices, sectorMatrices, ← matrixEquiv_mul,
    sectorProjection_pair_zero C CX CZ hs R hcorrect s t hst, matrixEquiv_zero]

lemma correctionMatrices_sq (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    (correctionMatrices C CX CZ R s).conjTranspose * correctionMatrices C CX CZ R s =
      sectorMatrices C CX CZ R s := by
  rw [correctionMatrices, ← matrixEquiv_star, ← matrixEquiv_mul,
    sectorCorrection_sq, sectorMatrices]

/-- Completeness is DERIVED from binary correctability on the entire physical space. -/
theorem recoveryKraus_complete (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    (∑ a, (recoveryKraus C CX CZ horth R a).conjTranspose * recoveryKraus C CX CZ horth R a) = 1 :=
  completedKraus_complete_unitVector _ _ (codeUnitVector CX CZ horth)
    (sectorMatrices_self C CX CZ R) (sectorMatrices_sq C CX CZ R)
    (sectorMatrices_pair_zero C CX CZ hs R hcorrect)
    (codeUnitVector_norm CX CZ horth) (correctionMatrices_sq C CX CZ R)

/-- The actual completed channel is trace preserving on ALL physical matrices. -/
theorem recovery_trace (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (ρ : Mat (n := n)) : Matrix.trace (krausMap (recoveryKraus C CX CZ horth R) ρ) = Matrix.trace ρ :=
  krausMap_trace _ (recoveryKraus_complete C CX CZ horth hs R hcorrect) ρ

/-- Genuine complete positivity for every finite ancilla. -/
theorem recovery_completely_positive (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (R : Finset (Fin n)) {γ : Type*} [Fintype γ]
    (ρ : Matrix (Bits n × γ) (Bits n × γ) ℂ) (hρ : ρ.PosSemidef) :
    (amplifiedMap (recoveryKraus C CX CZ horth R) ρ).PosSemidef :=
  krausMap_completely_positive _ _ hρ

lemma error_state_in_sector_sum (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    (∑ s : Sector C R, sectorProjection C CX CZ R s) *
      (errorOperator e * ρ * star (errorOperator e)) = errorOperator e * ρ * star (errorOperator e) := by
  calc
    _ = ((∑ s : Sector C R, sectorProjection C CX CZ R s) * errorOperator e * codeProjection CX CZ) *
        ρ * codeProjection CX CZ * star (errorOperator e) := by
      conv_lhs => rw [← hρ]
      simp only [mul_assoc]
    _ = errorOperator e * ρ * star (errorOperator e) := by
      rw [sectorProjection_sum_error C CX CZ hs R hcorrect e]
      simpa only [mul_assoc] using congrArg
        (fun T : Op (n := n) => errorOperator e * T * star (errorOperator e)) hρ

lemma correctionMatrices_recovers (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    krausMap (correctionMatrices C CX CZ R)
      (matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose) =
        matrixEquiv ρ := by
  have hh := congrArg (fun T : Op (n := n) => matrixEquiv T)
    (correction_sum_recovers C CX CZ hs R hcorrect e ρ hρ)
  simpa only [map_sum, matrixEquiv_mul, matrixEquiv_star,
    correctionMatrices, krausMap] using hh

lemma error_state_matrix_sector_sum (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e : Error R) (ρ : Op (n := n))
    (hρ : codeProjection CX CZ * ρ * codeProjection CX CZ = ρ) :
    familySum (sectorMatrices C CX CZ R) *
      (matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose) =
      matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose := by
  have hh := congrArg (fun T : Op (n := n) => matrixEquiv T)
    (error_state_in_sector_sum C CX CZ hs R hcorrect e ρ hρ)
  simpa only [map_sum, matrixEquiv_mul, matrixEquiv_star, sectorMatrices, familySum] using hh

/-- The single constructed full-input CPTP channel corrects EVERY supported
Pauli on EVERY actual code-supported complex matrix, not just density matrices. -/
theorem recovery_all_supported_paulis (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Mat (n := n))
    (hρ : matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ) :
    krausMap (recoveryKraus C CX CZ horth R)
      (matrixEquiv (errorOperator e) * ρ * (matrixEquiv (errorOperator e)).conjTranspose) = ρ := by
  obtain ⟨σ, rfl⟩ := matrixEquiv.surjective ρ
  change matrixEquiv (codeProjection CX CZ) * matrixEquiv σ *
    matrixEquiv (codeProjection CX CZ) = matrixEquiv σ at hρ
  change krausMap (recoveryKraus C CX CZ horth R)
    (matrixEquiv (errorOperator e) * matrixEquiv σ * (matrixEquiv (errorOperator e)).conjTranspose) =
      matrixEquiv σ
  have hσ : codeProjection CX CZ * σ * codeProjection CX CZ = σ := by
    apply matrixEquiv.injective
    change matrixEquiv (codeProjection CX CZ * σ * codeProjection CX CZ) = matrixEquiv σ
    simpa only [matrixEquiv_mul] using hρ
  rw [recoveryKraus, completedMap_of_supported _ _ _ _
    (error_state_matrix_sector_sum C CX CZ hs R hcorrect e σ hσ)]
  exact correctionMatrices_recovers C CX CZ hs R hcorrect e σ hσ

/-- The principal actual finite-matrix CSS instance permits redundant rows,
zero checks, the empty region, and n=0. -/
theorem actual_css_pauli_recovery {xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n))
    (hcorrect : (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R) :
    ∃ (K : Sector (CSSMatrices.toBinaryStabilizer HX HZ orth) R ⊕ Bits n → Mat (n := n)),
      (∑ a, (K a).conjTranspose * K a = 1) ∧
      (∀ (e : Error R) (ρ : Mat (n := n)),
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) * ρ *
          matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        krausMap K (matrixEquiv (errorOperator e) * ρ * (matrixEquiv (errorOperator e)).conjTranspose) = ρ) := by
  let C := CSSMatrices.toBinaryStabilizer HX HZ orth
  let CX := CSSDistance.rowSpace HX
  let CZ := CSSDistance.rowSpace HZ
  have ho : CX ≤ perp CZ := matrix_orthogonality HX HZ orth
  have hs : C.stabilizer = CX.prod CZ := CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth
  refine ⟨recoveryKraus C CX CZ ho R,
    recoveryKraus_complete C CX CZ ho hs R hcorrect, ?_⟩
  exact fun e ρ hρ => recovery_all_supported_paulis C CX CZ ho hs R hcorrect e ρ hρ

end
end CSSErrorSectors
