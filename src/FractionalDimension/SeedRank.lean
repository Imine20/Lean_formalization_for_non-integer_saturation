import FractionalDimension.TannerSeed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Nonempty ordinary logical sector from a proved seed row-count estimate

The argument uses the nondegeneracy of the actual binary symplectic form.
It makes no distance, LDPC, expander, or construction-existence assumption.
-/

namespace FractionalDimension

namespace SeedRank

lemma pauli_finrank (n : ℕ) : Module.finrank F2 (Pauli n) = 2 * n := by
  simp [Pauli, two_mul]

/-- Fewer than n independent stabilizers guarantee an ordinary logical Pauli. -/
theorem hasLogical_of_finrank_lt {n : ℕ} (C : BinaryStabilizer n)
    (h : Module.finrank F2 C.stabilizer < n) : C.HasLogical := by
  have hrank : Module.finrank F2 C.centralizer =
      2 * n - Module.finrank F2 C.stabilizer := by
    rw [C.centralizer_eq_orthogonal]
    exact (LinearMap.BilinForm.finrank_orthogonal
      (B := symplecticBilin n) (symplecticBilin_nondegenerate n)
      (symplecticBilin_isRefl n) C.stabilizer).trans (by rw [pauli_finrank])
  by_contra hnone
  have heq : C.centralizer = C.stabilizer := by
    apply le_antisymm
    · intro p hp
      by_contra hmem
      exact hnone ⟨p, hp, hmem⟩
    · exact C.stabilizer_le_centralizer
  rw [heq] at hrank
  omega

/-- Redundant rows only decrease rank; no independent-row hypothesis is used. -/
theorem commutingRows_finrank_le_card {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Pauli n) (h : ∀ i j, symplectic (g i) (g j) = 0) :
    Module.finrank F2 (BinaryStabilizer.ofCommutingRows g h).stabilizer ≤
      Fintype.card ι :=
  finrank_range_le_card g

theorem commutingRows_hasLogical {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Pauli n) (h : ∀ i j, symplectic (g i) (g j) = 0)
    (hcount : Fintype.card ι < n) :
    (BinaryStabilizer.ofCommutingRows g h).HasLogical :=
  hasLogical_of_finrank_lt _ (lt_of_le_of_lt (commutingRows_finrank_le_card g h) hcount)

/-- A concrete CSS check-count estimate supplies the required logical-sector witness. -/
theorem css_hasLogical {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0)
    (hcount : xChecks + zChecks < n) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).HasLogical := by
  apply commutingRows_hasLogical
  simpa using hcount


/-- The actual occurrence-labeled Tanner seed has a logical Pauli whenever its
printed row-count inequality is strict. No toy family is substituted. -/
theorem tanner_hasLogical {G I J U V R Z : Type*}
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype Z]
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (hcount : 2 * Fintype.card G * Fintype.card U * Fintype.card V +
      2 * Fintype.card G * Fintype.card R * Fintype.card Z <
        Fintype.card G * Fintype.card I * Fintype.card J) :
    (TannerSeed.code a b invI invJ u v r z hA hB).HasLogical := by
  apply commutingRows_hasLogical
  simpa only [TannerSeed.generator_card, TannerSeed.face_card] using hcount
end SeedRank
end FractionalDimension
