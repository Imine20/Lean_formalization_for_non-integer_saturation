import FractionalDimension.StarCompletion
import Mathlib.Data.Fintype.BigOperators

/-!
Raw generator occurrences in the manuscript's actual pair-XOR star completion.
No distinct-value compression is performed. The center type need not be finite.
-/
namespace FractionalDimension.GeneratingPresentation
open scoped BigOperators

variable {n : ℕ} {C : BinaryStabilizer n} {V : Type*}

/-- `ofFinite` preserves every indexed occurrence, including repeated values. -/
theorem ofFinite_occurrence_card {ι : Type*} [Fintype ι]
    (g : ι → Pauli n) (hg : Submodule.span F2 (Set.range g) = C.stabilizer)
    (q : Fin n) :
    Nat.card {j : Fin (ofFinite g hg).generatorCount //
      nonidentityAt ((ofFinite g hg).generator j) q} =
      Nat.card {i : ι // nonidentityAt (g i) q} := by
  classical
  simp only [Nat.card_eq_fintype_card]
  change Fintype.card {j : Fin (Fintype.card ι) //
    nonidentityAt (g ((Fintype.equivFin ι).symm j)) q} = _
  apply Fintype.card_congr
  exact
    { toFun := fun j => ⟨(Fintype.equivFin ι).symm j.val, j.property⟩
      invFun := fun i => ⟨Fintype.equivFin ι i.val, by simpa using i.property⟩
      left_inv := fun j => Subtype.ext (by simp)
      right_inv := fun i => Subtype.ext (by simp) }

/-- A raw pair-XOR occurrence is charged to a nontrivial endpoint and its
actual center fiber. The two tags retain the ordered endpoint position. -/
theorem starGenerator_occurrence_card_le (P : GeneratingPresentation C)
    (center : Fin P.generatorCount → V) (A B : ℕ)
    (hcenter : ∀ v, Nat.card {i : Fin P.generatorCount // center i = v} ≤ A)
    (hbase : ∀ q : Fin n,
      Nat.card {i : Fin P.generatorCount // nonidentityAt (P.generator i) q} ≤ B)
    (q : Fin n) :
    Nat.card {s : Sum (Fin P.generatorCount) (StarPair P center) //
      nonidentityAt (starGenerator P center s) q} ≤ B + 2*A*B := by
  classical
  rw [Nat.card_eq_fintype_card]
  let Hit := {i : Fin P.generatorCount // nonidentityAt (P.generator i) q}
  let Fiber : Hit → Type := fun i =>
    {j : Fin P.generatorCount // center j = center i.val}
  let Target := Hit ⊕ ((Σ i : Hit, Fiber i) ⊕ (Σ i : Hit, Fiber i))
  let code : {s : Sum (Fin P.generatorCount) (StarPair P center) //
      nonidentityAt (starGenerator P center s) q} → Target := fun s =>
    match s with
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr ij, h⟩ =>
      if hi : nonidentityAt (P.generator ij.val.1) q then
        .inr (.inl ⟨⟨ij.val.1, hi⟩, ⟨ij.val.2, ij.property.1.symm⟩⟩)
      else
        .inr (.inr ⟨⟨ij.val.2,
          (nonidentityAt_add_subset _ _ q h).resolve_left hi⟩,
          ⟨ij.val.1, ij.property.1⟩⟩)
  let forget : Sum (Fin P.generatorCount) (StarPair P center) →
      Sum (Fin P.generatorCount) (Fin P.generatorCount × Fin P.generatorCount) :=
    fun s => match s with | .inl i => .inl i | .inr ij => .inr ij.val
  let decode : Target →
      Sum (Fin P.generatorCount) (Fin P.generatorCount × Fin P.generatorCount) :=
    fun s => match s with
    | .inl i => .inl i.val
    | .inr (.inl ij) => .inr (ij.1.val, ij.2.val)
    | .inr (.inr ji) => .inr (ji.2.val, ji.1.val)
  have hdecode : ∀ s, decode (code s) = forget s.val := by
    rintro ⟨s, hs⟩
    cases s with
    | inl i => rfl
    | inr ij =>
      by_cases hi : nonidentityAt (P.generator ij.val.1) q <;>
        simp [code, decode, forget, hi]
  have hforget : Function.Injective forget := by
    intro s t h
    cases s with
    | inl i =>
      cases t with
      | inl j => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr ij => cases h
    | inr ij =>
      cases t with
      | inl j => cases h
      | inr kl => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  have hcode : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    apply hforget
    calc
      forget s.val = decode (code s) := (hdecode s).symm
      _ = decode (code t) := congrArg decode h
      _ = forget t.val := hdecode t
  have hSigma : Fintype.card (Σ i : Hit, Fiber i) ≤ Fintype.card Hit * A := by
    rw [Fintype.card_sigma]
    calc
      ∑ i : Hit, Fintype.card (Fiber i) ≤ ∑ _i : Hit, A := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Nat.card_eq_fintype_card] using hcenter (center i.val)
      _ = Fintype.card Hit * A := by simp
  have hHit : Fintype.card Hit ≤ B := by
    simpa only [Nat.card_eq_fintype_card] using hbase q
  have hSigmaB : Fintype.card (Σ i : Hit, Fiber i) ≤ B*A :=
    hSigma.trans (Nat.mul_le_mul_right A hHit)
  calc
    _ ≤ Fintype.card Target := Fintype.card_le_of_injective code hcode
    _ = Fintype.card Hit +
        (Fintype.card (Σ i : Hit, Fiber i) + Fintype.card (Σ i : Hit, Fiber i)) := by
      simp only [Target, Fintype.card_sum]
    _ ≤ B + (B*A + B*A) := Nat.add_le_add hHit (Nat.add_le_add hSigmaB hSigmaB)
    _ = B + 2*A*B := by ring

/-- Occurrence participation of the original finite presentation after its
actual star completion. This is not a bound for a deduplicated replacement. -/
theorem starCompletion_occurrence_card_le (P : GeneratingPresentation C)
    (center : Fin P.generatorCount → V) (A B : ℕ)
    (hcenter : ∀ v, Nat.card {i : Fin P.generatorCount // center i = v} ≤ A)
    (hbase : ∀ q : Fin n,
      Nat.card {i : Fin P.generatorCount // nonidentityAt (P.generator i) q} ≤ B)
    (q : Fin n) :
    Nat.card {j : Fin (P.starCompletion center).generatorCount //
      nonidentityAt ((P.starCompletion center).generator j) q} ≤ B + 2*A*B := by
  classical
  unfold starCompletion
  rw [ofFinite_occurrence_card]
  exact starGenerator_occurrence_card_le P center A B hcenter hbase q

end FractionalDimension.GeneratingPresentation
