import GenericStabilizer.PauliErrorSectorsV1

/-! SOURCE_NOT_COMPILED. A complete finite Kraus correction family derived from
actual generic signed-Pauli error sectors. It corrects all supported complex
matrices; no canonical-syndrome, completeness, KL or reset certificate is assumed. -/
namespace GenericStabilizer.CoherentRecovery
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion
open GenericStabilizer.CoherentPauliLift
open scoped BigOperators ComplexOrder
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)

theorem correction_error_same (R : Finset (Fin n)) (e : Error R) :
    ∃ c : ℂ, star c * c = 1 ∧
      sectorCorrection L R (sectorOf C R e) * errorOperator e * projector L =
        c • projector L := by
  obtain ⟨c, hc, h⟩ := related_error_action_unit L _ e (representative_related C R e)
  refine ⟨c, hc, ?_⟩
  calc
    _ = projector L * (star (errorOperator (representative C R (sectorOf C R e))) *
        errorOperator e * projector L) := by simp only [sectorCorrection, mul_assoc]
    _ = c • projector L := by rw [h, mul_smul_comm, projector_sq]

theorem correction_error_different (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (s : Sector C R) (hsne : s ≠ sectorOf C R e) :
    sectorCorrection L R s * errorOperator e * projector L = 0 := by
  apply different_error_sandwich_zero L R hcorrect
  intro hh
  exact hsne (by simpa only [representative_sector] using (sectorOf_eq_iff C R _ _).mpr hh)

theorem conjugation_insert_projection (A ρ : Op (n := n))
    (hρ : projector L * ρ * projector L = ρ) :
    A * ρ * star A = (A * projector L) * ρ * star (A * projector L) := by
  rw [star_mul, projector_self]
  calc
    _ = A * (projector L * ρ * projector L) * star A := by rw [hρ]
    _ = _ := by simp only [mul_assoc]

theorem correction_term_same (R : Finset (Fin n)) (e : Error R) (ρ : Op (n := n))
    (hρ : projector L * ρ * projector L = ρ) :
    sectorCorrection L R (sectorOf C R e) * (errorOperator e * ρ * star (errorOperator e)) *
      star (sectorCorrection L R (sectorOf C R e)) = ρ := by
  obtain ⟨c, hc, he⟩ := correction_error_same L R e
  calc
    _ = (sectorCorrection L R (sectorOf C R e) * errorOperator e) * ρ *
        star (sectorCorrection L R (sectorOf C R e) * errorOperator e) := by
      simp only [star_mul, mul_assoc]
    _ = _ := conjugation_insert_projection L _ _ hρ
    _ = ρ := by
      rw [he]
      simp only [star_smul, projector_self, smul_mul_assoc, mul_smul_comm,
        smul_smul, hc, one_smul, hρ]

theorem correction_term_different (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (s : Sector C R) (hsne : s ≠ sectorOf C R e) (ρ : Op (n := n))
    (hρ : projector L * ρ * projector L = ρ) :
    sectorCorrection L R s * (errorOperator e * ρ * star (errorOperator e)) *
      star (sectorCorrection L R s) = 0 := by
  calc
    _ = (sectorCorrection L R s * errorOperator e) * ρ *
        star (sectorCorrection L R s * errorOperator e) := by
      simp only [star_mul, mul_assoc]
    _ = _ := conjugation_insert_projection L _ _ hρ
    _ = 0 := by rw [correction_error_different L R hcorrect e s hsne, zero_mul, zero_mul]

theorem correction_sum_recovers (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Op (n := n)) (hρ : projector L * ρ * projector L = ρ) :
    (∑ s : Sector C R, sectorCorrection L R s * (errorOperator e * ρ * star (errorOperator e)) *
      star (sectorCorrection L R s)) = ρ := by
  classical
  rw [Finset.sum_eq_single (sectorOf C R e)]
  · exact correction_term_same L R e ρ hρ
  · intro s _ hsne
    exact correction_term_different L R hcorrect e s hsne ρ hρ
  · simp

theorem sectorProjection_error_same (R : Finset (Fin n)) (e : Error R) :
    sectorProjection L R (sectorOf C R e) * errorOperator e * projector L =
      errorOperator e * projector L := by
  rw [sectorProjection, errorImage_related L _ e (representative_related C R e)]
  calc
    _ = errorOperator e * projector L * (star (errorOperator e) * errorOperator e) *
        projector L := by simp only [errorImage, mul_assoc]
    _ = _ := by simp only [errorOperator_star_mul, mul_one, mul_assoc, projector_sq]

theorem sectorProjection_error_different (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (s : Sector C R) (hsne : s ≠ sectorOf C R e) :
    sectorProjection L R s * errorOperator e * projector L = 0 := by
  calc
    _ = errorOperator (representative C R s) *
        (sectorCorrection L R s * errorOperator e * projector L) := by
      simp only [sectorProjection, errorImage, sectorCorrection, mul_assoc]
    _ = 0 := by rw [correction_error_different L R hcorrect e s hsne, mul_zero]

theorem sectorProjection_sum_error (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) :
    (∑ s : Sector C R, sectorProjection L R s) * errorOperator e * projector L =
      errorOperator e * projector L := by
  classical
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single (sectorOf C R e)]
  · exact sectorProjection_error_same L R e
  · intro s _ hsne
    exact sectorProjection_error_different L R hcorrect e s hsne
  · simp

def sectorMatrices (R : Finset (Fin n)) (s : Sector C R) : Mat (n := n) :=
  matrixEquiv (sectorProjection L R s)

def correctionMatrices (R : Finset (Fin n)) (s : Sector C R) : Mat (n := n) :=
  matrixEquiv (sectorCorrection L R s)

/-- Actual full-space correction plus actual complement reset, fixed before inputs. -/
def recoveryKraus (R : Finset (Fin n)) : Sector C R ⊕ Bits n → Mat (n := n) :=
  completedKraus (sectorMatrices L R) (correctionMatrices L R)
    (fun x => codeUnitVector L x)

theorem sectorMatrices_self (R : Finset (Fin n)) (s : Sector C R) :
    (sectorMatrices L R s).conjTranspose = sectorMatrices L R s := by
  rw [sectorMatrices, ← matrixEquiv_star, sectorProjection_self]

theorem sectorMatrices_sq (R : Finset (Fin n)) (s : Sector C R) :
    sectorMatrices L R s * sectorMatrices L R s = sectorMatrices L R s := by
  rw [sectorMatrices, ← matrixEquiv_mul, sectorProjection_sq]

theorem sectorMatrices_pair_zero (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (s t : Sector C R) (hst : s ≠ t) :
    sectorMatrices L R s * sectorMatrices L R t = 0 := by
  rw [sectorMatrices, sectorMatrices, ← matrixEquiv_mul,
    sectorProjection_pair_zero L R hcorrect s t hst, matrixEquiv_zero]

theorem correctionMatrices_sq (R : Finset (Fin n)) (s : Sector C R) :
    (correctionMatrices L R s).conjTranspose * correctionMatrices L R s = sectorMatrices L R s := by
  rw [correctionMatrices, ← matrixEquiv_star, ← matrixEquiv_mul, sectorCorrection_sq, sectorMatrices]

/-- No completeness or orthogonal-sector certificate is an input. -/
theorem recoveryKraus_complete (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    (∑ a, (recoveryKraus L R a).conjTranspose * recoveryKraus L R a) = 1 :=
  completedKraus_complete_unitVector _ _ (codeUnitVector L)
    (sectorMatrices_self L R) (sectorMatrices_sq L R)
    (sectorMatrices_pair_zero L R hcorrect) (codeUnitVector_norm L) (correctionMatrices_sq L R)

theorem error_state_in_sector_sum (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Op (n := n)) (hρ : projector L * ρ * projector L = ρ) :
    (∑ s : Sector C R, sectorProjection L R s) *
      (errorOperator e * ρ * star (errorOperator e)) = errorOperator e * ρ * star (errorOperator e) := by
  calc
    _ = ((∑ s : Sector C R, sectorProjection L R s) * errorOperator e * projector L) *
        ρ * projector L * star (errorOperator e) := by
      conv_lhs => rw [← hρ]
      simp only [mul_assoc]
    _ = errorOperator e * ρ * star (errorOperator e) := by
      rw [sectorProjection_sum_error L R hcorrect e]
      simpa only [mul_assoc] using congrArg
        (fun T : Op (n := n) => errorOperator e * T * star (errorOperator e)) hρ

theorem correctionMatrices_recovers (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Op (n := n)) (hρ : projector L * ρ * projector L = ρ) :
    krausMap (correctionMatrices L R)
      (matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose) =
        matrixEquiv ρ := by
  have hh := congrArg (fun T : Op (n := n) => matrixEquiv T)
    (correction_sum_recovers L R hcorrect e ρ hρ)
  simpa only [map_sum, matrixEquiv_mul, matrixEquiv_star, correctionMatrices, krausMap] using hh

theorem error_state_matrix_sector_sum (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Op (n := n)) (hρ : projector L * ρ * projector L = ρ) :
    familySum (sectorMatrices L R) *
      (matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose) =
        matrixEquiv (errorOperator e) * matrixEquiv ρ * (matrixEquiv (errorOperator e)).conjTranspose := by
  have hh := congrArg (fun T : Op (n := n) => matrixEquiv T)
    (error_state_in_sector_sum L R hcorrect e ρ hρ)
  simpa only [map_sum, matrixEquiv_mul, matrixEquiv_star, sectorMatrices, familySum] using hh

/-- The derived completed Kraus family corrects every actual supported Pauli. -/
theorem recovery_all_supported_paulis (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e : Error R) (ρ : Mat (n := n))
    (hρ : matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ) :
    krausMap (recoveryKraus L R)
      (matrixEquiv (errorOperator e) * ρ * (matrixEquiv (errorOperator e)).conjTranspose) = ρ := by
  obtain ⟨σ, rfl⟩ := matrixEquiv.surjective ρ
  change matrixEquiv (projector L) * matrixEquiv σ * matrixEquiv (projector L) =
    matrixEquiv σ at hρ
  change krausMap (recoveryKraus L R)
    (matrixEquiv (errorOperator e) * matrixEquiv σ *
      (matrixEquiv (errorOperator e)).conjTranspose) = matrixEquiv σ
  have hσ : projector L * σ * projector L = σ := by
    apply matrixEquiv.injective
    change matrixEquiv (projector L * σ * projector L) = matrixEquiv σ
    simpa only [matrixEquiv_mul] using hρ
  rw [recoveryKraus, completedMap_of_supported _ _ _ _
    (error_state_matrix_sector_sum L R hcorrect e σ hσ)]
  exact correctionMatrices_recovers L R hcorrect e σ hσ

end
end GenericStabilizer.CoherentRecovery
