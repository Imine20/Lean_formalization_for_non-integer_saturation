import ErasureTwirl
import KrausCompletion

/-! SOURCE ONLY: necessary information preservation for an ARBITRARY finite
rectangular-Kraus erasure decoder. This file does not claim the final CSS
operational iff. Its remaining code-commutant bridge is recorded separately. -/
namespace OperationalErasure
open CSSHilbert ErasureOperators20261016 ActualErasureTwirl CSSRecoveryCompletion
open scoped BigOperators
noncomputable section

/-- The actual operational premise: the supplied map recovers EVERY code-supported
complex matrix after the unchanged computational partial trace. -/
def RecoversSupported {n : ℕ} (R : Finset (Fin n))
    (Q : Matrix (Bits n) (Bits n) ℂ)
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ → Matrix (Bits n) (Bits n) ℂ) : Prop :=
  ∀ ρ : Matrix (Bits n) (Bits n) ℂ, Q * ρ * Q = ρ → D (partialTrace R ρ) = ρ

/-- Any finite Kraus family on the actual retained subsystem is allowed.
Completeness is the genuine trace-preserving equality; complete positivity is
the already proved finite-Kraus fact, not an extra assumed certificate. -/
def IsFiniteKrausErasureDecoder {n : ℕ} (R : Finset (Fin n))
    (Q : Matrix (Bits n) (Bits n) ℂ) {κ : Type*} [Fintype κ]
    (K : κ → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ) : Prop :=
  (∑ k, (K k).conjTranspose * K k) = 1 ∧ RecoversSupported R Q (krausMap K)

/-- Recovery forces injectivity of the ACTUAL partial trace on the supported
matrix algebra. This applies to all maps, so in particular to all CPTP decoders. -/
theorem partialTrace_injective_on_supported {n : ℕ} (R : Finset (Fin n))
    (Q : Matrix (Bits n) (Bits n) ℂ)
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ → Matrix (Bits n) (Bits n) ℂ)
    (hD : RecoversSupported R Q D) (ρ σ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : Q * ρ * Q = ρ) (hσ : Q * σ * Q = σ)
    (heq : partialTrace R ρ = partialTrace R σ) : ρ = σ := by
  calc
    ρ = D (partialTrace R ρ) := (hD ρ hρ).symm
    _ = D (partialTrace R σ) := congrArg D heq
    _ = σ := hD σ hσ

/-- Genuine computational erasure is invariant under every supported signed
Pauli conjugation, with the original XZ phase convention unchanged. -/
theorem partialTrace_local_pauli_conjugation {n : ℕ} (R : Finset (Fin n))
    (a b : Local R) (ρ : Matrix (Bits n) (Bits n) ℂ) :
    partialTrace R (U R a b * ρ * (U R a b).conjTranspose) = partialTrace R ρ := by
  classical
  ext v w
  simp only [partialTrace, conjugate_apply, restrict_join, sign_sq, one_mul,
    extend_translate, outside_join]
  let e : Local R ≃ Local R := {
    toFun := fun u => a + u
    invFun := fun u => a + u
    left_inv := by intro u; simp [← add_assoc, pairing_self_zero]
    right_inv := by intro u; simp [← add_assoc, pairing_self_zero]
  }
  calc
    (∑ u : Local R, ρ (join R (u + a) v) (join R (u + a) w)) =
        ∑ u : Local R, ρ (join R (a + u) v) (join R (a + u) w) := by
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (fun t : Local R => ρ (join R t v) (join R t w)) (add_comm u a)
    _ = ∑ u : Local R, ρ (join R (e u) v) (join R (e u) w) := by rfl
    _ = ∑ u : Local R, ρ (join R u v) (join R u w) :=
      Equiv.sum_comp e (fun u => ρ (join R u v) (join R u w))

/-- Therefore a local Pauli preserving the supported matrix algebra must act
trivially by conjugation on that algebra. The support condition is intermediate;
the final CSS necessity proof must DERIVE it from actual normalizer membership. -/
theorem recovered_local_pauli_conjugation {n : ℕ} (R : Finset (Fin n))
    (Q : Matrix (Bits n) (Bits n) ℂ)
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ → Matrix (Bits n) (Bits n) ℂ)
    (hD : RecoversSupported R Q D) (a b : Local R)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : Q * ρ * Q = ρ)
    (hUρ : Q * (U R a b * ρ * (U R a b).conjTranspose) * Q =
      U R a b * ρ * (U R a b).conjTranspose) :
    U R a b * ρ * (U R a b).conjTranspose = ρ :=
  partialTrace_injective_on_supported R Q D hD _ _ hUρ hρ
    (partialTrace_local_pauli_conjugation R a b ρ)

/-- The arbitrary finite-Kraus case, with no canonical-recovery restriction. -/
theorem finiteKraus_partialTrace_injective {n : ℕ} (R : Finset (Fin n))
    (Q : Matrix (Bits n) (Bits n) ℂ) {κ : Type*} [Fintype κ]
    (K : κ → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ)
    (hK : IsFiniteKrausErasureDecoder R Q K)
    (ρ σ : Matrix (Bits n) (Bits n) ℂ) (hρ : Q * ρ * Q = ρ) (hσ : Q * σ * Q = σ)
    (heq : partialTrace R ρ = partialTrace R σ) : ρ = σ :=
  partialTrace_injective_on_supported R Q (krausMap K) hK.2 ρ σ hρ hσ heq

end
end OperationalErasure
