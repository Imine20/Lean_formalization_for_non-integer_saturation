import GenericStabilizer.PauliCompressionDistanceV1
import CSSSectorQuotient
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
SOURCE_NOT_COMPILED. Actual signed non-CSS supported-error sectors.
All phases, the unit code vector and the error-image projection identities are
proved from the coherent lift; no recovery, scalar or completeness certificate
is a field. Binary Sector C R is reused without a CSS decomposition premise.
-/
namespace GenericStabilizer.CoherentRecovery
open CSSHilbert FractionalDimension CSSErrorSectors
open GenericStabilizer.CoherentPauliLift
open scoped BigOperators ComplexOrder
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} (L : CoherentPauliLift C)

/-- A genuine unit vector in the actual code, including zero encoded qubits/n=0. -/
theorem exists_unit_code_vector :
    ∃ ψ : Hilbert n, ψ ∈ codeSpace L ∧ ‖ψ‖ = 1 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Hilbert n, projector L f ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply projector_ne_zero L
    apply LinearMap.ext
    intro f
    exact hn f
  let v : Hilbert n := projector L f
  let ψ : Hilbert n := (‖v‖⁻¹ : ℂ) • v
  refine ⟨ψ, (codeSpace L).smul_mem _ (projector_mem L f), ?_⟩
  exact norm_smul_inv_norm (𝕜 := ℂ) hf

def codeUnitVector : Hilbert n := (exists_unit_code_vector L).choose

theorem codeUnitVector_mem : codeUnitVector L ∈ codeSpace L :=
  (exists_unit_code_vector L).choose_spec.1

theorem codeUnitVector_norm : ‖codeUnitVector L‖ = 1 :=
  (exists_unit_code_vector L).choose_spec.2

/-- The true signed stabilizer phase is retained as a complex unit. -/
theorem stabilizer_action_unit (p : Pauli n) (hp : p ∈ C.stabilizer) :
    ∃ c : ℂ, star c * c = 1 ∧ P p.1 p.2 * projector L = c • projector L := by
  let s : C.stabilizer := ⟨p, hp⟩
  obtain ⟨k, hk⟩ := L.phased s
  have hs : phase k • (P p.1 p.2 * projector L) = projector L := by
    simpa only [hk, smul_mul_assoc] using op_mul_projector L s
  have he : P p.1 p.2 * projector L = star (phase k) • projector L := by
    have h := congrArg (fun T : Op (n := n) => star (phase k) • T) hs
    simpa only [smul_smul, phase_star_mul, one_smul] using h
  refine ⟨star (phase k), ?_, he⟩
  rw [star_star, mul_comm, phase_star_mul]

/-- Related supported errors agree on the code up to the actual unit phase. -/
theorem related_error_action_unit {R : Finset (Fin n)} (e f : Error R)
    (hef : e.val + f.val ∈ C.stabilizer) :
    ∃ c : ℂ, star c * c = 1 ∧
      star (errorOperator e) * errorOperator f * projector L = c • projector L := by
  obtain ⟨a, ha, hact⟩ := stabilizer_action_unit L (e.val + f.val) hef
  have hc : star (errorPhase e f * a) * (errorPhase e f * a) = 1 := by
    calc
      _ = (star (errorPhase e f) * errorPhase e f) * (star a * a) := by
        rw [star_mul]
        ring
      _ = 1 := by rw [errorPhase_star, errorPhase_sq, ha, mul_one]
  refine ⟨errorPhase e f * a, hc, ?_⟩
  calc
    _ = errorPhase e f • (P (e.val+f.val).1 (e.val+f.val).2 * projector L) := by
      rw [errorOperator, errorOperator, P_star_mul_P, smul_mul_assoc]
      rfl
    _ = (errorPhase e f * a) • projector L := by rw [hact, smul_smul]

/-- Correctability derives the zero cross compression between distinct sectors. -/
theorem different_error_sandwich_zero (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e f : Error R) (hef : e.val + f.val ∉ C.stabilizer) :
    projector L * star (errorOperator e) * errorOperator f * projector L = 0 := by
  have hc : e.val + f.val ∉ C.centralizer := by
    intro h
    exact hef (hcorrect _ (supported_add e f) h)
  calc
    _ = projector L * (star (errorOperator e) * errorOperator f) * projector L := by
      simp only [mul_assoc]
    _ = errorPhase e f •
        (projector L * P (e.val+f.val).1 (e.val+f.val).2 * projector L) := by
      rw [errorOperator, errorOperator, P_star_mul_P, mul_smul_comm, smul_mul_assoc]
      rfl
    _ = 0 := by
      change errorPhase e f • sandwich L (P (e.val+f.val).1 (e.val+f.val).2) = 0
      rw [CoherentPauliLift.noncentralizer_sandwich_zero L _ hc, smul_zero]

def errorImage {R : Finset (Fin n)} (e : Error R) : Op (n := n) :=
  errorOperator e * projector L * star (errorOperator e)

theorem errorImage_self {R : Finset (Fin n)} (e : Error R) :
    star (errorImage L e) = errorImage L e := by
  simp only [errorImage, star_mul, star_star, projector_self, mul_assoc]

theorem errorImage_sq {R : Finset (Fin n)} (e : Error R) :
    errorImage L e * errorImage L e = errorImage L e := by
  calc
    _ = errorOperator e * (projector L *
        (star (errorOperator e) * errorOperator e) * projector L) *
        star (errorOperator e) := by simp only [errorImage, mul_assoc]
    _ = _ := by simp only [errorOperator_star_mul, mul_one, projector_sq, errorImage]

theorem errorImage_pair_zero (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (e f : Error R) (hef : e.val + f.val ∉ C.stabilizer) :
    errorImage L e * errorImage L f = 0 := by
  calc
    _ = errorOperator e * (projector L * star (errorOperator e) *
        errorOperator f * projector L) * star (errorOperator f) := by
      simp only [errorImage, mul_assoc]
    _ = 0 := by rw [different_error_sandwich_zero L R hcorrect e f hef,
      mul_zero, zero_mul]

theorem errorImage_related {R : Finset (Fin n)} (e f : Error R)
    (hef : e.val + f.val ∈ C.stabilizer) : errorImage L e = errorImage L f := by
  obtain ⟨c, hc, h⟩ := related_error_action_unit L e f hef
  have hleft : errorOperator f * projector L = c • (errorOperator e * projector L) := by
    have hh := congrArg (fun T : Op (n := n) => errorOperator e * T) h
    simpa only [← mul_assoc, errorOperator_mul_star, one_mul, mul_smul_comm] using hh
  symm
  calc
    errorImage L f = (errorOperator f * projector L) *
        star (errorOperator f * projector L) := by
      simp only [errorImage, star_mul, projector_self, mul_assoc,
        ← mul_assoc (projector L), projector_sq]
    _ = (c • (errorOperator e * projector L)) *
        star (c • (errorOperator e * projector L)) := by rw [hleft]
    _ = errorImage L e := by
      simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hc,
        one_smul, star_mul, projector_self]
      simp only [mul_assoc, ← mul_assoc (projector L), projector_sq, errorImage]

def sectorProjection (R : Finset (Fin n)) (s : Sector C R) : Op (n := n) :=
  errorImage L (representative C R s)

def sectorCorrection (R : Finset (Fin n)) (s : Sector C R) : Op (n := n) :=
  projector L * star (errorOperator (representative C R s))

theorem sectorProjection_self (R : Finset (Fin n)) (s : Sector C R) :
    star (sectorProjection L R s) = sectorProjection L R s := errorImage_self L _

theorem sectorProjection_sq (R : Finset (Fin n)) (s : Sector C R) :
    sectorProjection L R s * sectorProjection L R s = sectorProjection L R s :=
  errorImage_sq L _

theorem sectorProjection_pair_zero (R : Finset (Fin n)) (hcorrect : C.Correctable R)
    (s t : Sector C R) (hst : s ≠ t) :
    sectorProjection L R s * sectorProjection L R t = 0 := by
  apply errorImage_pair_zero L R hcorrect
  intro hh
  have he := (sectorOf_eq_iff C R _ _).mpr hh
  exact hst (by simpa only [representative_sector] using he)

theorem sectorCorrection_sq (R : Finset (Fin n)) (s : Sector C R) :
    star (sectorCorrection L R s) * sectorCorrection L R s = sectorProjection L R s := by
  simp only [sectorCorrection, star_mul, star_star, projector_self,
    mul_assoc, ← mul_assoc (projector L), projector_sq, sectorProjection, errorImage]

end
end GenericStabilizer.CoherentRecovery
