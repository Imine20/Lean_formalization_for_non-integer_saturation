import FractionalDimension.Stabilizer
import FractionalDimension.Covering

/-!
# Exact external graph and distance inputs

The records below are theorem arguments, never global logical declarations.
The covering-to-separator lemma and BGKL distance theorem are explicit
mathematical inputs to this first formalized reduction.
-/

namespace FractionalDimension

/-- A concrete balanced vertex separator of an induced subgraph. -/
structure BalancedSeparator {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) where
  left : Finset (Fin N)
  cut : Finset (Fin N)
  right : Finset (Fin N)
  partition : left ∪ cut ∪ right = U
  left_cut : Disjoint left cut
  left_right : Disjoint left right
  cut_right : Disjoint cut right
  left_balanced : 3 * left.card ≤ 2 * U.card
  right_balanced : 3 * right.card ≤ 2 * U.card
  separated : ∀ v ∈ left, ∀ w ∈ right, ¬ G.Adj v w

/-- Uniform hereditary separators, in the original ambient graph.
Bounding all induced subgraphs also bounds subgraphs obtained by deleting edges. -/
def HereditarySeparators (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) (c : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (m : ℕ) (U : Finset (Fin (n m))),
      ∃ S : BalancedSeparator (G m) U,
        (S.cut.card : ℝ) ≤ B * (U.card : ℝ) ^ c

/-- The genuine graph-theoretic covering-to-separator statement.
This input is explicit; its random-shell proof is not claimed formalized here. -/
def AssouadSeparatorInput : Prop :=
  ∀ (n : ℕ → ℕ) (G : (m : ℕ) → SimpleGraph (Fin (n m))) (s : ℝ),
    1 < s → UniformCover n G s →
      HereditarySeparators n G (1 - 1 / s)

/-- Degree-independent BGKL distance ceiling for arbitrary generating families.
The distance is an ordinary-Pauli lower-bound certificate. The logical sector
is required nonempty. No connectedness, generator weight, row independence,
participation, geometry, or CSS restriction is present in this input. -/
def BGKLDistanceInput : Prop :=
  ∀ (n : ℕ → ℕ) (C : (m : ℕ) → BinaryStabilizer (n m)) (d : ℕ → ℕ)
    (P : (m : ℕ) → GeneratingPresentation (C m)) (c : ℝ),
    (∀ m, (C m).HasLogical) →
    (∀ m, (C m).DistanceAtLeast (d m)) →
    0 < c → c < 1 →
    HereditarySeparators n (fun m => (P m).graph) c →
    ∃ A : ℝ, 0 < A ∧
      ∀ m, (d m : ℝ) ≤ A * (n m : ℝ) ^ c

/-- Precisely the two external theorem interfaces used by the reduction. -/
structure ExternalInputs : Prop where
  assouad_separator : AssouadSeparatorInput
  bgkl_distance : BGKLDistanceInput

end FractionalDimension