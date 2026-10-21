import Bridge.Detectability
import FractionalDimension.CSSDistance

namespace CSSHilbert
open FractionalDimension
variable {n xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

include orth
theorem matrix_orthogonality : CSSDistance.rowSpace HX ≤ perp (CSSDistance.rowSpace HZ) := by
  intro a ha b hb
  have hp := CSSDistance.pureX_mem_stabilizer_of_mem_rowSpace HX HZ orth a ha
  have hq := CSSDistance.pureZ_mem_stabilizer_of_mem_rowSpace HX HZ orth b hb
  have hs := (CSSMatrices.toBinaryStabilizer HX HZ orth).isotropic _ hp _ hq
  simpa [symplectic, dot, mul_comm] using hs

theorem matrix_centralizer (p : Pauli n) :
    p ∈ (CSSMatrices.toBinaryStabilizer HX HZ orth).centralizer ↔
      p.1 ∈ perp (CSSDistance.rowSpace HZ) ∧ p.2 ∈ perp (CSSDistance.rowSpace HX) := by
  constructor
  · intro h
    constructor
    · intro b hb
      have he := h (0,b) (CSSDistance.pureZ_mem_stabilizer_of_mem_rowSpace HX HZ orth b hb)
      simpa [symplectic, dot, mul_comm] using he
    · intro a ha
      have he := h (a,0) (CSSDistance.pureX_mem_stabilizer_of_mem_rowSpace HX HZ orth a ha)
      simpa [symplectic, dot, Finset.sum_neg_distrib, mul_comm] using he
  · rintro ⟨ha,hb⟩ s hs
    rw [CSSDistance.stabilizer_eq_prod_rowSpaces] at hs
    rw [symplectic, Finset.sum_sub_distrib]
    change dot p.1 s.2 - dot p.2 s.1 = 0
    rw [dot_comm p.1 s.2, ha s.2 hs.2, dot_comm p.2 s.1, hb s.1 hs.1, sub_self]

/-- The existing binary Logical predicate exactly detects nonscalar physical compression. -/
theorem matrix_logical_iff_nonscalar (p : Pauli n) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ↔
      ¬∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
        c • LinearMap.id := by
  rw [scalar_compression_iff _ _ (matrix_orthogonality HX HZ orth)]
  change (p ∈ (CSSMatrices.toBinaryStabilizer HX HZ orth).centralizer ∧
    p ∉ (CSSMatrices.toBinaryStabilizer HX HZ orth).stabilizer) ↔ _
  rw [matrix_centralizer, CSSDistance.stabilizer_eq_prod_rowSpaces]
  change _ ↔ ¬¬_
  exact not_not.symm

/-- Minimum Pauli support defined from actual nonscalar orthogonal compression.
The infimum of the empty set of natural weights is zero on both sides. -/
noncomputable def quantumPauliDistance : ℕ := sInf {w | ∃ p : Pauli n,
  (¬∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
    c • LinearMap.id) ∧ pauliWeight p = w}

noncomputable def binaryPauliDistance : ℕ := sInf {w | ∃ p : Pauli n,
  (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧ pauliWeight p = w}

theorem quantumPauliDistance_eq : quantumPauliDistance HX HZ = binaryPauliDistance HX HZ orth := by
  unfold quantumPauliDistance binaryPauliDistance
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, matrix_logical_iff_nonscalar HX HZ orth]

/-- The binary correctability predicate is exactly the Pauli scalar-compression criterion.
This theorem does not assert recovery-channel existence. -/
theorem correctable_iff_pauli_scalar (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
      ∀ p : Pauli n, Supported p R →
        ∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
          c • LinearMap.id := by
  rw [BinaryStabilizer.correctable_iff_no_logical]
  simp only [matrix_logical_iff_nonscalar HX HZ orth, not_not]

/-- Physical dimension of the common eigenspace of the original matrices. -/
theorem matrix_physicalDimension : Module.finrank ℂ (rowCode HX HZ) =
    2 ^ (n - Module.finrank F2 (CSSDistance.rowSpace HZ) -
      Module.finrank F2 (CSSDistance.rowSpace HX)) := by
  have he := rowCode_eq_cosetCode (fun i j => HX i j) (fun i j => HZ i j)
  have hd := physicalDimension_pow _ _ (matrix_orthogonality HX HZ orth)
  exact (congrArg (fun W : Submodule ℂ (Hilbert n) => Module.finrank ℂ W) he).trans hd
end CSSHilbert
