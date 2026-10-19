import GenericStabilizer.PauliCorrectionCPTPV1
import GenericStabilizer.PhysicalErasureNecessityV1

/-! SOURCE_NOT_COMPILED. Generic actual-H erasure recovery and abstract finite-
matrix CPTP iff. The sufficient witness is constructed; arbitrary CPTP maps in
the necessary implication are not assumed to admit a Kraus representation. -/
namespace GenericStabilizer.CoherentRecovery
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion
open CSSRectangularRecovery ActualErasureTwirl ErasureOperators20261016
open GenericStabilizer.CoherentPauliLift
open scoped BigOperators ComplexOrder
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)

/-- One actual rectangular family, chosen before all retained input matrices. -/
def erasureRecoveryKraus (R : Finset (Fin n)) :
    (Sector C R ⊕ Bits n) × Local R → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ :=
  composeKraus (recoveryKraus L R) (V R) (dimensionScale (d R))

theorem erasureRecoveryKraus_complete (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    (∑ a, (erasureRecoveryKraus L R a).conjTranspose * erasureRecoveryKraus L R a) = 1 := by
  classical
  exact composeKraus_complete _ _ _ (recoveryKraus_complete L R hcorrect)
    (V_star_mul_self R) (dimensionScale_normalizes (d R) (d_pos R))

/-- The genuine trace identity is on ALL retained input matrices. -/
theorem erasureRecovery_trace (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (τ : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ) :
    Matrix.trace (krausMap (erasureRecoveryKraus L R) τ) = Matrix.trace τ :=
  krausMap_trace _ (erasureRecoveryKraus_complete L R hcorrect) τ

/-- Positivity holds on EVERY finite identity amplification. -/
theorem erasureRecovery_completely_positive (R : Finset (Fin n))
    {γ : Type*} [Fintype γ]
    (τ : Matrix (ActualErasureTwirl.Complement R × γ) (ActualErasureTwirl.Complement R × γ) ℂ) (hτ : τ.PosSemidef) :
    (amplifiedMap (erasureRecoveryKraus L R) τ).PosSemidef :=
  krausMap_completely_positive _ _ hτ

theorem recover_local_pauli (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (a b : Local R) (ρ : Mat (n := n))
    (hρ : matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ) :
    krausMap (recoveryKraus L R) (U R a b * ρ * (U R a b).conjTranspose) = ρ :=
  recovery_all_supported_paulis L R hcorrect
    ⟨(extendBits R a, extendBits R b), CSSRectangularRecovery.extended_pauli_supported R a b⟩ ρ hρ

theorem recover_pauli_twirl (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (ρ : Mat (n := n))
    (hρ : matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ) :
    krausMap (recoveryKraus L R)
      (((d R : ℂ)^2)⁻¹ • ∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) = ρ := by
  classical
  change (krausLinearMap (recoveryKraus L R)) _ = _
  rw [map_smul, map_sum]
  simp_rw [map_sum]
  simp_rw [show ∀ a b : Local R,
      (krausLinearMap (recoveryKraus L R)) (U R a b * ρ * (U R a b).conjTranspose) = ρ from
    fun a b => recover_local_pauli L R hcorrect a b ρ hρ]
  simp only [Finset.sum_const, Finset.card_univ]
  ext x y
  simp only [Matrix.smul_apply]
  simp only [smul_eq_mul, nsmul_eq_mul]
  change ((d R : ℂ)^2)⁻¹ * ((d R : ℂ) * ((d R : ℂ) * ρ x y)) = ρ x y
  field_simp [d_complex_ne_zero R]

/-- All complex code-corner matrices, not merely a chosen family of densities. -/
theorem erasureRecovery_corrects (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (ρ : Mat (n := n))
    (hρ : matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ) :
    krausMap (erasureRecoveryKraus L R) (partialTrace R ρ) = ρ := by
  calc
    _ = (dimensionScale (d R) * star (dimensionScale (d R))) •
        krausMap (recoveryKraus L R) (krausMap (V R) (partialTrace R ρ)) :=
      composeKraus_channel _ _ _ _
    _ = krausMap (recoveryKraus L R)
        ((d R : ℂ)⁻¹ • ∑ t : Local R, V R t * partialTrace R ρ * (V R t).conjTranspose) := by
      rw [dimensionScale_square (d R) (d_pos R)]
      exact (map_smul (krausLinearMap (recoveryKraus L R)) _ _).symm
    _ = krausMap (recoveryKraus L R)
        (((d R : ℂ)^2)⁻¹ • ∑ a : Local R, ∑ b : Local R, U R a b * ρ * (U R a b).conjTranspose) :=
      congrArg (krausMap (recoveryKraus L R)) (mixed_reinsertion_eq_pauli_twirl R ρ)
    _ = ρ := recover_pauli_twirl L R hcorrect ρ hρ

/-- CP/TP are derived from actual Kraus completeness, never supplied certificates. -/
theorem erasureRecovery_isCPTP (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    OperationalErasure.AbstractCPTP.IsCPTP (krausLinearMap (erasureRecoveryKraus L R)) :=
  OperationalErasure.AbstractCPTP.finiteKraus_isCPTP _ (erasureRecoveryKraus_complete L R hcorrect)

/-- Actual generic non-CSS H, with no externally supplied lift, basis or decoder. -/
theorem actual_H_erasure_recovery (H : PhysicalPauliSubgroup n) (R : Finset (Fin n))
    (hcorrect : H.binaryCode.Correctable R) :
    ∃ K : (Sector H.binaryCode R ⊕ Bits n) × Local R → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ,
      (∑ a, (K a).conjTranspose * K a) = 1 ∧
      ∀ ρ : Mat (n := n),
        matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
        krausMap K (partialTrace R ρ) = ρ :=
  ⟨erasureRecoveryKraus H.coherentLift R, erasureRecoveryKraus_complete H.coherentLift R hcorrect,
    fun ρ hρ => erasureRecovery_corrects H.coherentLift R hcorrect ρ hρ⟩

/-- Arbitrary genuine abstract CPTP decoders in the necessary direction; one
explicit finite Kraus witness in the sufficient direction. All n/k/regions. -/
theorem actual_H_abstract_cptp_erasure_iff (H : PhysicalPauliSubgroup n) (R : Finset (Fin n)) :
    H.binaryCode.Correctable R ↔
      ∃ D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ,
        OperationalErasure.AbstractCPTP.IsCPTP D ∧
        ∀ ρ : Mat (n := n), ρ.PosSemidef → Matrix.trace ρ = 1 →
          matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
          D (partialTrace R ρ) = ρ := by
  constructor
  · intro hcorrect
    refine ⟨krausLinearMap (erasureRecoveryKraus H.coherentLift R),
      erasureRecovery_isCPTP H.coherentLift R hcorrect, ?_⟩
    intro ρ _ _ hρ
    exact erasureRecovery_corrects H.coherentLift R hcorrect ρ hρ
  · rintro ⟨D, hD, hstates⟩
    exact OperationalNecessity.actual_H_abstract_cptp_density_decoder_implies_correctable H R D hD hstates

end
end GenericStabilizer.CoherentRecovery
