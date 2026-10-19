import GenericStabilizer.PauliCompressionDistanceV1
import OperationalErasure.AbstractCPTPIff

/-!
SOURCE_NOT_COMPILED. Necessary binary correctability for arbitrary complex-linear
recovery of the actual signed-H code densities. No CP/TP/Kraus representation,
rank, nonzero-code, normalizer, scalar-compression or decoder certificate is
supplied. This leaf deliberately does not assert the generic sufficient direction.
The private phase proof and code-independent matrix route are adapted from the
immutable OperationalErasure.ArbitraryLinearNecessity source2f1acca10a2a.
-/
namespace GenericStabilizer.OperationalNecessity
open GenericStabilizer.CoherentPauliLift
open CSSHilbert FractionalDimension CSSErrorSectors OperationalErasure
open ErasureOperators20261016 ActualErasureTwirl
open scoped BigOperators ComplexOrder
noncomputable section
variable {n : ℕ}

private theorem pauli_star_phase (a b : Bits n) :
    star (P a b) = sign (dot b a) • P a b := by
  rw [P_star]
  ext f x
  change sign (dot b x) * f (x+a) =
    sign (dot b a) * (sign (dot b (x+a)) * f (x+a))
  rw [dot_add_right, sign_add]
  symm
  calc
    sign (dot b a) * (sign (dot b x) * sign (dot b a) * f (x+a)) =
        (sign (dot b a) * sign (dot b a)) * (sign (dot b x) * f (x+a)) := by ring
    _ = sign (dot b x) * f (x+a) := by rw [sign_sq, one_mul]

private theorem normalizer_commutes_projector {C : BinaryStabilizer n}
    (L : CoherentPauliLift C) (p : Pauli n) (hp : p ∈ C.centralizer) :
    projector L * P p.1 p.2 = P p.1 p.2 * projector L := by
  have hpu : projector L * P p.1 p.2 * projector L = P p.1 p.2 * projector L :=
    centralizer_sandwich L p hp
  have hps : projector L * star (P p.1 p.2) * projector L =
      star (P p.1 p.2) * projector L := by
    rw [pauli_star_phase]
    simp only [mul_smul_comm, smul_mul_assoc, hpu]
  have hr : projector L * P p.1 p.2 * projector L = projector L * P p.1 p.2 := by
    simpa only [star_mul, projector_self, star_star, mul_assoc] using congrArg star hps
  exact hr.symm.trans hpu

/-- Genuine PSD trace-one restoration extends to every complex matrix in the
actual projection corner. Q's structural properties are derived from L. -/
theorem actual_density_iff_all_supported {C : BinaryStabilizer n}
    (L : CoherentPauliLift C) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ) :
    (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ →
      D (partialTrace R ρ) = ρ) ↔ RecoversSupported R (matrixEquiv (projector L)) D := by
  let Q := matrixEquiv (projector L)
  have hself : Q.conjTranspose = Q := by
    simpa only [Q, matrixEquiv_star] using congrArg matrixEquiv (projector_self L)
  have hid : Q * Q = Q := by
    simpa only [Q, matrixEquiv_mul] using congrArg matrixEquiv (projector_sq L)
  exact fixed_density_iff_fixed_supported Q hself hid (D.comp (actualPartialTraceLinearMap R))

/-- Any complex-linear density decoder forces actual binary correctability.
The normalizer and corner-commutation facts are conclusions inside the proof. -/
theorem arbitrary_linear_density_decoder_implies_correctable {C : BinaryStabilizer n}
    (L : CoherentPauliLift C) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector L) * ρ * matrixEquiv (projector L) = ρ →
      D (partialTrace R ρ) = ρ) : C.Correctable R := by
  classical
  have hD := (actual_density_iff_all_supported L R D).mp hstates
  intro p hsupport hcentral
  let Q := matrixEquiv (projector L)
  let M := matrixEquiv (P p.1 p.2)
  have hself : Q.conjTranspose = Q := by
    simpa only [Q, matrixEquiv_star] using congrArg matrixEquiv (projector_self L)
  have hid : Q * Q = Q := by
    simpa only [Q, matrixEquiv_mul] using congrArg matrixEquiv (projector_sq L)
  have hQM : Q * M = M * Q := by
    simpa only [Q, M, matrixEquiv_mul] using
      congrArg matrixEquiv (normalizer_commutes_projector L p hcentral)
  have hMQstar : M.conjTranspose * Q = Q * M.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul, hself] using congrArg Matrix.conjTranspose hQM
  have hunit : M.conjTranspose * M = 1 := by
    simpa only [M, matrixEquiv_mul, matrixEquiv_star, matrixEquiv_one] using
      congrArg matrixEquiv (P_star_mul p.1 p.2)
  have hax : extendBits R (restrict R p.1) = p.1 := by
    funext i
    by_cases hi : i ∈ R
    · simp [extendBits, join, restrict, hi]
    · simp [extendBits, join, hi, (hsupport i hi).1]
  have hbx : extendBits R (restrict R p.2) = p.2 := by
    funext i
    by_cases hi : i ∈ R
    · simp [extendBits, join, restrict, hi]
    · simp [extendBits, join, hi, (hsupport i hi).2]
  have hM : U R (restrict R p.1) (restrict R p.2) = M := by
    simp only [U, hax, hbx, M]
  have hcorner : ∀ X : Matrix (Bits n) (Bits n) ℂ,
      Q * X * Q = X → M * X = X * M := by
    intro X hX
    have hconj : Q * (M * X * M.conjTranspose) * Q = M * X * M.conjTranspose := by
      calc
        Q * (M * X * M.conjTranspose) * Q = (Q * M) * X * (M.conjTranspose * Q) := by
          simp only [Matrix.mul_assoc]
        _ = (M * Q) * X * (Q * M.conjTranspose) := by rw [hQM, hMQstar]
        _ = M * (Q * X * Q) * M.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = M * X * M.conjTranspose := by rw [hX]
    have hinv : partialTrace R (M * X * M.conjTranspose) = partialTrace R X := by
      rw [← hM]
      exact partialTrace_local_pauli_conjugation R (restrict R p.1) (restrict R p.2) X
    have he : M * X * M.conjTranspose = X :=
      partialTrace_injective_on_supported R Q D hD _ _ hconj hX hinv
    calc
      M * X = (M * X * M.conjTranspose) * M := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one]
      _ = X * M := congrArg (fun A => A * M) he
  obtain ⟨c, hc⟩ := scalar_on_projection_of_commutes Q M hself hid hcorner
  have hscalar : sandwich L (P p.1 p.2) = c • projector L := by
    apply matrixEquiv.injective
    change matrixEquiv (projector L * P p.1 p.2 * projector L) =
      matrixEquiv (c • projector L)
    simpa only [matrixEquiv_mul, map_smul, Q, M] using hc
  have hn := (pauli_sandwich_scalar_iff L p).mp ⟨c, hscalar⟩
  by_contra hp
  exact hn ⟨hcentral, hp⟩

/-- Necessity for the actual physical subgroup, with no supplied lift field. -/
theorem actual_H_arbitrary_linear_density_decoder_implies_correctable
    (H : PhysicalPauliSubgroup n) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
      D (partialTrace R ρ) = ρ) : H.binaryCode.Correctable R :=
  arbitrary_linear_density_decoder_implies_correctable H.coherentLift R D hstates

/-- An arbitrary abstract CPTP decoder is included through its genuine defining
linearity. No finite-Kraus representability theorem is needed for necessity. -/
theorem actual_H_abstract_cptp_density_decoder_implies_correctable
    (H : PhysicalPauliSubgroup n) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (_hCPTP : OperationalErasure.AbstractCPTP.IsCPTP D)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (projector H.coherentLift) * ρ * matrixEquiv (projector H.coherentLift) = ρ →
      D (partialTrace R ρ) = ρ) : H.binaryCode.Correctable R :=
  actual_H_arbitrary_linear_density_decoder_implies_correctable H R D hstates

end
end GenericStabilizer.OperationalNecessity