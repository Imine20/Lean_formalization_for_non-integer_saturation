import FractionalDimension.Correctability
import FractionalDimension.EncodedDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# The correctable-tripartition dimension bound

The conclusion k <= |T| is proved by finite binary symplectic linear algebra.
Correctability is the concrete no-supported-logical predicate from Correctability.
No entropy, distance, locality, row-independence, or dimension-bound theorem is
an additional hypothesis.
-/

namespace FractionalDimension

variable {n : ℕ}

/-- Restriction is a linear equivalence from supported Paulis to their two
coordinate functions on the region. -/
noncomputable def supportCoordinates (U : Finset (Fin n)) :
    supportSubmodule U ≃ₗ[F2]
      (({i : Fin n // i ∈ U} → F2) × ({i : Fin n // i ∈ U} → F2)) where
  toFun p := (fun i => p.val.1 i.val, fun i => p.val.2 i.val)
  invFun p := ⟨
    (fun i => if hi : i ∈ U then p.1 ⟨i, hi⟩ else 0,
     fun i => if hi : i ∈ U then p.2 ⟨i, hi⟩ else 0),
    by
      intro i hi
      simp [hi]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ U
      · simp [hi]
      · simpa [hi] using (p.property i hi).1.symm
    · funext i
      by_cases hi : i ∈ U
      · simp [hi]
      · simpa [hi] using (p.property i hi).2.symm
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]
  map_add' p q := rfl
  map_smul' a p := rfl

/-- A region with a qubits has exactly 2a independent binary Pauli coordinates. -/
theorem supportSubmodule_finrank (U : Finset (Fin n)) :
    Module.finrank F2 (supportSubmodule U) = 2 * U.card := by
  rw [(supportCoordinates U).finrank_eq]
  simp [two_mul]

/-- The ordinary rank-complement identity for the concrete nondegenerate form. -/
theorem finrank_add_symplecticOrthogonal (W : Submodule F2 (Pauli n)) :
    Module.finrank F2 W + Module.finrank F2 (symplecticOrthogonal W) = 2 * n := by
  have hdim := LinearMap.BilinForm.finrank_orthogonal
    (B := symplecticBilin n) (symplecticBilin_nondegenerate n)
    (symplecticBilin_isRefl n) W
  have hle : Module.finrank F2 W ≤ 2 * n := by
    simpa only [SeedRank.pauli_finrank] using (Submodule.finrank_le W)
  change Module.finrank F2 (symplecticOrthogonal W) =
    Module.finrank F2 (Pauli n) - Module.finrank F2 W at hdim
  rw [SeedRank.pauli_finrank] at hdim
  omega

namespace BinaryStabilizer


/-- Isotropy and nondegeneracy give the usual r <= n stabilizer-rank bound. -/
theorem stabilizer_finrank_le_qubits (C : BinaryStabilizer n) :
    Module.finrank F2 C.stabilizer ≤ n := by
  have hle := Submodule.finrank_mono C.stabilizer_le_centralizer
  have hdim := finrank_add_symplecticOrthogonal C.stabilizer
  rw [← C.centralizer_eq_orthogonal] at hdim
  omega

/-- The ordinary encoded-qubit count and stabilizer rank sum to n. -/
theorem encodedQubits_add_stabilizer_finrank (C : BinaryStabilizer n) :
    C.encodedQubits + Module.finrank F2 C.stabilizer = n := by
  have hle := C.stabilizer_finrank_le_qubits
  unfold encodedQubits
  omega

/-- Correctability identifies the centralizing and stabilizer-supported spaces. -/
theorem Correctable.centralizer_inf_support_eq {C : BinaryStabilizer n}
    {U : Finset (Fin n)} (hU : C.Correctable U) :
    C.centralizer ⊓ supportSubmodule U = C.stabilizer ⊓ supportSubmodule U := by
  apply le_antisymm
  · intro p hp
    exact ⟨hU p hp.2 hp.1, hp.2⟩
  · intro p hp
    exact ⟨C.stabilizer_le_centralizer hp.1, hp.2⟩

/-- The regional stabilizer-rank identity underlying the dimension bound. -/
theorem Correctable.rank_balance {C : BinaryStabilizer n}
    {U : Finset (Fin n)} (hU : C.Correctable U) :
    Module.finrank F2 C.stabilizer +
      Module.finrank F2 ↥(C.stabilizer ⊓ supportSubmodule U) =
      2 * U.card +
        Module.finrank F2 ↥(C.stabilizer ⊓ supportSubmodule Uᶜ) := by
  classical
  have hortho :
      symplecticOrthogonal (C.stabilizer ⊔ supportSubmodule Uᶜ) =
        C.stabilizer ⊓ supportSubmodule U := by
    rw [symplecticOrthogonal_sup, ← C.centralizer_eq_orthogonal,
      symplecticOrthogonal_support, compl_compl]
    exact hU.centralizer_inf_support_eq
  have hdim := finrank_add_symplecticOrthogonal
    (C.stabilizer ⊔ supportSubmodule Uᶜ)
  rw [hortho] at hdim
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    C.stabilizer (supportSubmodule Uᶜ)
  rw [supportSubmodule_finrank] at hsup
  have hcard : U.card + Uᶜ.card = n := by
    simp
  omega

/-- Two disjoint correctable regions force the stabilizer rank to be at least
the sum of their sizes. This requires no generating presentation at all. -/
theorem correctable_disjoint_rank_lower
    (C : BinaryStabilizer n) (A B : Finset (Fin n))
    (hA : C.Correctable A) (hB : C.Correctable B)
    (hAB : Disjoint A B) :
    A.card + B.card ≤ Module.finrank F2 C.stabilizer := by
  classical
  have hBA : supportSubmodule B ≤ supportSubmodule Aᶜ := by
    intro p hp
    apply supported_mono _ hp
    intro i hi
    apply Finset.mem_compl.mpr
    intro hiA
    exact Finset.disjoint_left.mp hAB hiA hi
  have hAB' : supportSubmodule A ≤ supportSubmodule Bᶜ := by
    intro p hp
    apply supported_mono _ hp
    intro i hi
    apply Finset.mem_compl.mpr
    intro hiB
    exact Finset.disjoint_left.mp hAB hi hiB
  have hmonoA := Submodule.finrank_mono
    (inf_le_inf_left C.stabilizer hBA)
  have hmonoB := Submodule.finrank_mono
    (inf_le_inf_left C.stabilizer hAB')
  have hbalA := hA.rank_balance
  have hbalB := hB.rank_balance
  omega

/-- The k <= |T| bound for a genuine disjoint correctable tripartition, proved
algebraically instead of assuming the entropy conclusion. -/
theorem correctable_tripartition_dimension_bound
    (C : BinaryStabilizer n) (A B T : Finset (Fin n))
    (hA : C.Correctable A) (hB : C.Correctable B)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : A ∪ B ∪ T = Finset.univ) :
    C.encodedQubits ≤ T.card := by
  classical
  have hABT : Disjoint (A ∪ B) T := Finset.disjoint_union_left.mpr ⟨hAT, hBT⟩
  have hcards : A.card + B.card + T.card = n := by
    have hc := Finset.card_union_of_disjoint hABT
    rw [Finset.card_union_of_disjoint hAB, hcover, Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  have hrank := C.correctable_disjoint_rank_lower A B hA hB hAB
  unfold encodedQubits
  omega

end BinaryStabilizer

end FractionalDimension
