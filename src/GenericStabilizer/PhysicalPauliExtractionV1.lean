import GenericStabilizer.CoherentPauliLiftV2
import Bridge.StabilizerGroup

/-!
SOURCE_NOT_COMPILED. Extract a coherent full-label representation from an ACTUAL
Pauli-operator subgroup. The only data are its subgroup, literal signed-Pauli
membership and exclusion of negative identity; no dimension, scalar-compression,
correctability, distance or decoder conclusion is assumed.
-/
namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ}

structure PhysicalPauliSubgroup (n : ℕ) where
  group : Subgroup (OperatorUnits n)
  phased : ∀ u ∈ group, ∃ p : Pauli n, ∃ k : Fin 4,
    u.val = phase k • P p.1 p.2
  negative_identity_not_mem : (-1 : OperatorUnits n) ∉ group

/-- Literal multiplication, with the true mixed-XZ sign retained. -/
theorem phased_P_mul (p q : Pauli n) (z w : ℂ) :
    (z • P p.1 p.2) * (w • P q.1 q.2) =
      (z*w*sign (dot p.2 q.1)) • P (p+q).1 (p+q).2 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  change (z*w) • (P p.1 p.2).comp (P q.1 q.2) = _
  rw [P_mul, smul_smul]
  rfl

theorem phase_cases (k : Fin 4) :
    phase k = 1 ∨ phase k = -1 ∨ phase k * phase k = -1 := by
  fin_cases k
  · left; rfl
  · right; right; norm_num [phase, Complex.I_sq]
  · right; left; norm_num [phase, Complex.I_sq]
  · right; right; norm_num [phase, pow_succ, Complex.I_sq]

namespace PhysicalPauliSubgroup
variable (H : PhysicalPauliSubgroup n)

/-- A scalar in the genuine subgroup must be identity: imaginary phases square to -I. -/
theorem scalar_eq_one (u : H.group) (z : ℂ)
    (hu : (u : OperatorUnits n).val = z • (1 : Module.End ℂ (Hilbert n))) : u = 1 := by
  have hPzero : P (0 : Bits n) 0 = (1 : Module.End ℂ (Hilbert n)) := by
    change (X (0 : Bits n)).comp (Z 0) = 1
    rw [X_zero, Z_zero]
    rfl
  obtain ⟨p, k, hk⟩ := H.phased u u.property
  have hp : p = 0 := by
    apply (phased_pauli_label_unique p 0 (phase k) z (phase_ne_zero k) _).1
    change phase k • P p.1 p.2 = z • P (0 : Bits n) 0
    rw [hPzero]
    exact hk.symm.trans hu
  have hv : (u : OperatorUnits n).val = phase k • (1 : Module.End ℂ (Hilbert n)) := by
    rw [hp] at hk
    change (u : OperatorUnits n).val = phase k • P (0 : Bits n) 0 at hk
    exact hk.trans (congrArg (fun T : Module.End ℂ (Hilbert n) => phase k • T) hPzero)
  rcases phase_cases k with hpos | hneg | himag
  · apply Subtype.ext
    apply Units.ext
    simpa [hpos] using hv
  · have he : (u : OperatorUnits n) = -1 := by
      apply Units.ext
      simpa [hneg] using hv
    exact False.elim (H.negative_identity_not_mem (he ▸ u.property))
  · have he : (u : OperatorUnits n) * (u : OperatorUnits n) = -1 := by
      apply Units.ext
      change (u : OperatorUnits n).val * (u : OperatorUnits n).val =
        -(1 : Module.End ℂ (Hilbert n))
      simp only [hv, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
        himag, neg_one_smul]
    exact False.elim (H.negative_identity_not_mem
      (he ▸ H.group.mul_mem u.property u.property))

/-- The binary label exists from the literal signed-Pauli membership data. -/
def label (u : H.group) : Pauli n := (H.phased u u.property).choose

theorem label_phased (u : H.group) : ∃ k : Fin 4,
    (u : OperatorUnits n).val = phase k • P (H.label u).1 (H.label u).2 :=
  (H.phased u u.property).choose_spec

theorem label_unique (u : H.group) (p : Pauli n) (k : Fin 4)
    (hu : (u : OperatorUnits n).val = phase k • P p.1 p.2) : H.label u = p := by
  obtain ⟨j, hj⟩ := H.label_phased u
  exact (phased_pauli_label_unique (H.label u) p (phase j) (phase k)
    (phase_ne_zero j) (hj.symm.trans hu)).1

@[simp] theorem label_one : H.label 1 = 0 := by
  apply H.label_unique 1 0 0
  simp [phase, P]
  rfl

theorem label_mul (u v : H.group) : H.label (u*v) = H.label u + H.label v := by
  obtain ⟨k, hk⟩ := H.label_phased u
  obtain ⟨j, hj⟩ := H.label_phased v
  obtain ⟨r, hr⟩ := H.label_phased (u*v)
  have he : phase r • P (H.label (u*v)).1 (H.label (u*v)).2 =
      (phase k * phase j * sign (dot (H.label u).2 (H.label v).1)) •
        P (H.label u + H.label v).1 (H.label u + H.label v).2 := by
    rw [← hr]
    change (u : OperatorUnits n).val * (v : OperatorUnits n).val = _
    rw [hk, hj]
    exact phased_P_mul _ _ _ _
  exact (phased_pauli_label_unique _ _ _ _ (phase_ne_zero r) he).1

theorem eq_one_of_label_zero (u : H.group) (hu : H.label u = 0) : u = 1 := by
  have hPzero : P (0 : Bits n) 0 = (1 : Module.End ℂ (Hilbert n)) := by
    change (X (0 : Bits n)).comp (Z 0) = 1
    rw [X_zero, Z_zero]
    rfl
  obtain ⟨k, hk⟩ := H.label_phased u
  apply H.scalar_eq_one u (phase k)
  rw [hu] at hk
  change (u : OperatorUnits n).val = phase k • P (0 : Bits n) 0 at hk
  exact hk.trans (congrArg (fun T : Module.End ℂ (Hilbert n) => phase k • T) hPzero)

theorem label_inv (u : H.group) : H.label u⁻¹ = - H.label u := by
  have h := H.label_mul u u⁻¹
  rw [mul_inv_cancel, H.label_one] at h
  have hz : H.label u + H.label u⁻¹ = 0 := h.symm
  calc
    H.label u⁻¹ = -H.label u + (H.label u + H.label u⁻¹) := by abel
    _ = -H.label u := by rw [hz, add_zero]

/-- Excluding -I proves that every label has exactly one actual signed operator. -/
theorem label_injective : Function.Injective H.label := by
  intro u v huv
  have hz : H.label (u*v⁻¹) = 0 := by
    rw [H.label_mul, H.label_inv, huv, add_neg_cancel]
  exact mul_inv_eq_one.mp (H.eq_one_of_label_zero (u*v⁻¹) hz)

theorem mul_commute (u v : H.group) : u*v = v*u := by
  apply H.label_injective
  rw [H.label_mul, H.label_mul, add_comm]

/-- The actual phase quotient is an F2 submodule, not a supplied range/isomorphism. -/
def labelSpace : Submodule F2 (Pauli n) where
  carrier := Set.range H.label
  zero_mem' := ⟨1, H.label_one⟩
  add_mem' := by
    rintro p q ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u*v, H.label_mul u v⟩
  smul_mem' := by
    intro c p hp
    fin_cases c
    · change (0 : F2) • p ∈ Set.range H.label
      rw [zero_smul]
      exact ⟨1, H.label_one⟩
    · change (1 : F2) • p ∈ Set.range H.label
      rw [one_smul]
      exact hp

/-- Commutation of actual signed operators forces the real binary symplectic form to vanish. -/
theorem labels_isotropic (u v : H.group) : symplectic (H.label u) (H.label v) = 0 := by
  obtain ⟨k, hk⟩ := H.label_phased u
  obtain ⟨j, hj⟩ := H.label_phased v
  have hcomm := congrArg (fun w : H.group => (w : OperatorUnits n).val)
    (H.mul_commute u v)
  change (u : OperatorUnits n).val * (v : OperatorUnits n).val =
    (v : OperatorUnits n).val * (u : OperatorUnits n).val at hcomm
  rw [hk, hj] at hcomm
  have hphase := (phased_pauli_label_unique
    (H.label u + H.label v) (H.label v + H.label u)
    (phase k * phase j * sign (dot (H.label u).2 (H.label v).1))
    (phase j * phase k * sign (dot (H.label v).2 (H.label u).1))
    (mul_ne_zero (mul_ne_zero (phase_ne_zero k) (phase_ne_zero j))
      (sign_ne_zero _)) (by simpa only [phased_P_mul] using hcomm)).2
  have hsign : sign (dot (H.label u).2 (H.label v).1) =
      sign (dot (H.label v).2 (H.label u).1) := by
    apply mul_left_cancel₀ (mul_ne_zero (phase_ne_zero k) (phase_ne_zero j))
    calc
      phase k * phase j * sign (dot (H.label u).2 (H.label v).1) =
          phase j * phase k * sign (dot (H.label v).2 (H.label u).1) := hphase
      _ = phase k * phase j * sign (dot (H.label v).2 (H.label u).1) := by ring
  have hdot := sign_injective hsign
  change (∑ i, ((H.label u).1 i * (H.label v).2 i -
    (H.label u).2 i * (H.label v).1 i)) = 0
  rw [Finset.sum_sub_distrib]
  change dot (H.label u).1 (H.label v).2 - dot (H.label u).2 (H.label v).1 = 0
  rw [dot_comm (H.label u).1 (H.label v).2, ← hdot, sub_self]

def binaryCode : BinaryStabilizer n where
  stabilizer := H.labelSpace
  isotropic := by
    rintro p ⟨u, rfl⟩ q ⟨v, rfl⟩
    exact H.labels_isotropic u v

/-- Inverting the derived label bijection chooses the unique actual group member. -/
def representative (s : H.binaryCode.stabilizer) : H.group := s.property.choose

theorem representative_label (s : H.binaryCode.stabilizer) :
    H.label (H.representative s) = s.val := s.property.choose_spec

@[simp] theorem representative_zero : H.representative 0 = 1 := by
  apply H.label_injective
  rw [H.representative_label, H.label_one]
  rfl

theorem representative_add (s t : H.binaryCode.stabilizer) :
    H.representative (s+t) = H.representative s * H.representative t := by
  apply H.label_injective
  rw [H.representative_label, H.label_mul, H.representative_label, H.representative_label]
  rfl

def coherentLift : CoherentPauliLift H.binaryCode where
  op s := (H.representative s : OperatorUnits n).val
  map_zero := by rw [H.representative_zero]; rfl
  map_add := by intro s t; rw [H.representative_add]; rfl
  phased := by
    intro s
    obtain ⟨k, hk⟩ := H.label_phased (H.representative s)
    exact ⟨k, by simpa only [H.representative_label] using hk⟩

theorem representative_surjective : Function.Surjective H.representative := by
  intro u
  refine ⟨⟨H.label u, ⟨u, rfl⟩⟩, ?_⟩
  apply H.label_injective
  exact H.representative_label _

/-- The derived code is literally H's common positive-one eigenspace. -/
theorem coherent_fixed_iff (f : Hilbert n) :
    f ∈ CoherentPauliLift.codeSpace H.coherentLift ↔
      ∀ u : H.group, (u : OperatorUnits n).val f = f := by
  constructor
  · intro hf u
    obtain ⟨s, rfl⟩ := H.representative_surjective u
    exact hf s
  · intro hf s
    exact hf (H.representative s)

end PhysicalPauliSubgroup
end
end GenericStabilizer
