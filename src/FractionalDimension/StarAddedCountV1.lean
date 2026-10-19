import FractionalDimension.StarOccurrence

/-! SOURCE_NOT_COMPILED. The raw Star adds only linearly many nonzero pair rows
when its actual indexed participation is bounded. Base identity rows are retained
and need not be bounded in number. No distinct-value or injectivity premise is used.
-/
namespace FractionalDimension.GeneratingPresentation
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : BinaryStabilizer n} {V : Type*}

/-- A genuine nonzero mixed Pauli has at least one active qubit, including n=0. -/
theorem pauli_exists_active_of_ne_zero (p : Pauli n) (hp : p ≠ 0) :
    ∃ q : Fin n, nonidentityAt p q := by
  classical
  by_contra h
  apply hp
  have hz (q : Fin n) : p.1 q = 0 ∧ p.2 q = 0 := by
    have hn : ¬nonidentityAt p q := fun hq => h ⟨q, hq⟩
    simpa [nonidentityAt] using hn
  exact Prod.ext (funext (fun q => (hz q).1)) (funext (fun q => (hz q).2))

/-- Charge each appended nonzero pair INDEX to one actual qubit incidence. -/
theorem starPair_card_le_of_completion_occurrence (P : GeneratingPresentation C)
    (center : Fin P.generatorCount → V) (K : ℕ)
    (hK : ∀ q : Fin n,
      Nat.card {j : Fin (P.starCompletion center).generatorCount //
        nonidentityAt ((P.starCompletion center).generator j) q} ≤ K) :
    Nat.card (StarPair P center) ≤ n * K := by
  classical
  let Label := Sum (Fin P.generatorCount) (StarPair P center)
  let Hit (q : Fin n) := {s : Label // nonidentityAt (starGenerator P center s) q}
  have hHit (q : Fin n) : Nat.card (Hit q) ≤ K := by
    have h := hK q
    unfold starCompletion at h
    rw [ofFinite_occurrence_card] at h
    exact h
  have active (p : StarPair P center) :
      ∃ q : Fin n, nonidentityAt (starGenerator P center (Sum.inr p)) q :=
    pauli_exists_active_of_ne_zero _ p.property.2.2
  let Target := Σ q : Fin n, Hit q
  let code : StarPair P center → Target := fun p =>
    ⟨(active p).choose, ⟨Sum.inr p, (active p).choose_spec⟩⟩
  let forget : Target → Label := fun x => x.2.val
  have injective : Function.Injective code := by
    intro p q h
    have hc := congrArg forget h
    change (Sum.inr p : Label) = Sum.inr q at hc
    exact Sum.inr.inj hc
  have hcard : Nat.card (StarPair P center) ≤ ∑ q : Fin n, Nat.card (Hit q) := by
    simpa only [Target, Nat.card_eq_fintype_card, Fintype.card_sigma] using
      Fintype.card_le_of_injective code injective
  calc
    Nat.card (StarPair P center) ≤ ∑ q : Fin n, Nat.card (Hit q) := hcard
    _ ≤ ∑ _q : Fin n, K := Finset.sum_le_sum (fun q _ => hHit q)
    _ = n * K := by simp

/-- Exact raw cardinality, including arbitrary zero or repeated BASE indices. -/
theorem starCompletion_generatorCount_eq (P : GeneratingPresentation C)
    (center : Fin P.generatorCount → V) :
    (P.starCompletion center).generatorCount = P.generatorCount + Nat.card (StarPair P center) := by
  classical
  change Fintype.card (Sum (Fin P.generatorCount) (StarPair P center)) = _
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- Precisely an O(n) ADDITION bound, without bounding the number of zero BASE rows. -/
theorem starCompletion_generatorCount_le_add_of_occurrence (P : GeneratingPresentation C)
    (center : Fin P.generatorCount → V) (K : ℕ)
    (hK : ∀ q : Fin n,
      Nat.card {j : Fin (P.starCompletion center).generatorCount //
        nonidentityAt ((P.starCompletion center).generator j) q} ≤ K) :
    (P.starCompletion center).generatorCount ≤ P.generatorCount + n * K := by
  rw [starCompletion_generatorCount_eq]
  exact Nat.add_le_add_left (starPair_card_le_of_completion_occurrence P center K hK) _

end
end FractionalDimension.GeneratingPresentation
