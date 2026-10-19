import FractionalDimension.Correctability
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Actual ordinary Pauli distance as an attained finite minimum

The finite set contains every Pauli in the actual centralizer and outside the
full stabilizer. Its weight image has a minimum whenever HasLogical holds.
No distance certificate is used to define the minimum, and no enumeration is run.
-/

namespace FractionalDimension

namespace DistanceMinimum

variable {n : ℕ}

theorem weight_eq_zero_iff (p : Pauli n) : pauliWeight p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro h
    have hempty : Finset.univ.filter (nonidentityAt p) = ∅ :=
      Finset.card_eq_zero.mp h
    have hno : ∀ i, ¬ nonidentityAt p i := by
      intro i hi
      have hm : i ∈ Finset.univ.filter (nonidentityAt p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at hm
      exact Finset.notMem_empty i hm
    apply Prod.ext
    · funext i
      have hz : p.1 i = 0 ∧ p.2 i = 0 := by simpa [nonidentityAt] using hno i
      exact hz.1
    · funext i
      have hz : p.1 i = 0 ∧ p.2 i = 0 := by simpa [nonidentityAt] using hno i
      exact hz.2
  · rintro rfl
    simp [pauliWeight, nonidentityAt]

theorem weight_le_qubits (p : Pauli n) : pauliWeight p ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

end DistanceMinimum

namespace BinaryStabilizer

variable {n : ℕ}

/-- Every actual nontrivial logical Pauli, as a finite set of binary vectors. -/
noncomputable def logicalPaulis (C : BinaryStabilizer n) : Finset (Pauli n) := by
  classical
  exact Finset.univ.filter C.Logical

@[simp] theorem mem_logicalPaulis (C : BinaryStabilizer n) (p : Pauli n) :
    p ∈ C.logicalPaulis ↔ C.Logical p := by
  classical
  simp [logicalPaulis]

/-- The finite image of actual ordinary Pauli weights. -/
noncomputable def logicalWeights (C : BinaryStabilizer n) : Finset ℕ := by
  classical
  exact C.logicalPaulis.image pauliWeight

@[simp] theorem mem_logicalWeights (C : BinaryStabilizer n) (w : ℕ) :
    w ∈ C.logicalWeights ↔ ∃ p : Pauli n, C.Logical p ∧ pauliWeight p = w := by
  classical
  simp [logicalWeights]

theorem logicalPaulis_nonempty (C : BinaryStabilizer n) (h : C.HasLogical) :
    C.logicalPaulis.Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, (C.mem_logicalPaulis p).mpr hp⟩

theorem logicalWeights_nonempty (C : BinaryStabilizer n) (h : C.HasLogical) :
    C.logicalWeights.Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨pauliWeight p, (C.mem_logicalWeights _).mpr ⟨p, hp, rfl⟩⟩

/-- The actual ordinary distance, independently of all generating presentations. -/
noncomputable def ordinaryDistance (C : BinaryStabilizer n) (h : C.HasLogical) : ℕ :=
  C.logicalWeights.min' (C.logicalWeights_nonempty h)

theorem ordinaryDistance_proof_irrel (C : BinaryStabilizer n)
    (h h' : C.HasLogical) : C.ordinaryDistance h = C.ordinaryDistance h' := rfl


theorem ordinaryDistance_isLeast (C : BinaryStabilizer n) (h : C.HasLogical) :
    IsLeast (↑C.logicalWeights : Set ℕ) (C.ordinaryDistance h) :=
  Finset.isLeast_min' C.logicalWeights (C.logicalWeights_nonempty h)

/-- A genuine nontrivial ordinary logical operator attains the distance. -/
theorem ordinaryDistance_attained (C : BinaryStabilizer n) (h : C.HasLogical) :
    ∃ p : Pauli n, C.Logical p ∧ pauliWeight p = C.ordinaryDistance h := by
  apply (C.mem_logicalWeights _).mp
  exact Finset.min'_mem C.logicalWeights (C.logicalWeights_nonempty h)

theorem ordinaryDistance_le_weight (C : BinaryStabilizer n) (h : C.HasLogical)
    (p : Pauli n) (hp : C.Logical p) : C.ordinaryDistance h ≤ pauliWeight p := by
  have hm : pauliWeight p ∈ C.logicalWeights :=
    (C.mem_logicalWeights _).mpr ⟨p, hp, rfl⟩
  exact Finset.min'_le C.logicalWeights (pauliWeight p) hm

/-- Certificates are equivalent to genuine lower bounds for the actual minimum. -/
theorem distanceAtLeast_iff_le_ordinaryDistance (C : BinaryStabilizer n)
    (h : C.HasLogical) (d : ℕ) :
    C.DistanceAtLeast d ↔ d ≤ C.ordinaryDistance h := by
  constructor
  · intro hd
    obtain ⟨p, hp, hw⟩ := C.ordinaryDistance_attained h
    exact (hd p hp).trans_eq hw
  · intro hd p hp
    exact hd.trans (C.ordinaryDistance_le_weight h p hp)

theorem ordinaryDistance_certified (C : BinaryStabilizer n) (h : C.HasLogical) :
    C.DistanceAtLeast (C.ordinaryDistance h) :=
  (C.distanceAtLeast_iff_le_ordinaryDistance h _).mpr le_rfl

theorem ordinaryDistance_pos (C : BinaryStabilizer n) (h : C.HasLogical) :
    0 < C.ordinaryDistance h := by
  obtain ⟨p, hp, hw⟩ := C.ordinaryDistance_attained h
  have hpzero : p ≠ 0 := by
    intro hz
    exact hp.2 (hz ▸ C.stabilizer.zero_mem)
  have hweight : pauliWeight p ≠ 0 :=
    fun hz => hpzero ((DistanceMinimum.weight_eq_zero_iff p).mp hz)
  omega

theorem ordinaryDistance_le_qubits (C : BinaryStabilizer n) (h : C.HasLogical) :
    C.ordinaryDistance h ≤ n := by
  obtain ⟨p, hp, hw⟩ := C.ordinaryDistance_attained h
  rw [← hw]
  exact DistanceMinimum.weight_le_qubits p

/-- A certified lower bound and a matching actual logical witness fix the exact distance. -/
theorem ordinaryDistance_eq_of_lower_witness (C : BinaryStabilizer n)
    (h : C.HasLogical) (d : ℕ) (hd : C.DistanceAtLeast d)
    (p : Pauli n) (hp : C.Logical p) (hw : pauliWeight p = d) :
    C.ordinaryDistance h = d := by
  apply le_antisymm
  · exact (C.ordinaryDistance_le_weight h p hp).trans_eq hw
  · exact (C.distanceAtLeast_iff_le_ordinaryDistance h d).mp hd

/-- A logical lift with an upper weight bound gives an upper bound on the real distance. -/
theorem ordinaryDistance_le_of_logical_witness (C : BinaryStabilizer n)
    (h : C.HasLogical) (D : ℕ) (p : Pauli n)
    (hp : C.Logical p) (hw : pauliWeight p ≤ D) :
    C.ordinaryDistance h ≤ D :=
  (C.ordinaryDistance_le_weight h p hp).trans hw

end BinaryStabilizer
end FractionalDimension
