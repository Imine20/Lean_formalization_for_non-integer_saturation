import FractionalDimension.PresentationBounds
import FractionalDimension.IndexedPresentations

/-! Bounded participation after retaining every distinct generator value.
This is an existential witness result. No participation bound is asserted for
arbitrary redundant named lists, and no such bound restricts the beta0 domain. -/
namespace FractionalDimension.DistinctParticipation
open scoped Classical

noncomputable def activeIndices {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (q : Fin n) : Finset (Fin P.generatorCount) :=
  Finset.univ.filter (fun j => nonidentityAt (P.generator j) q)

noncomputable def participation {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (q : Fin n) : ℕ := (activeIndices P q).card

/-- The entire value set, including zero and every nonlocal/mixed value, is kept. -/
noncomputable def distinct {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) : GeneratingPresentation C :=
  GeneratingPresentation.ofIndexed P.generator P.span_eq

theorem distinct_range {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) :
    Set.range (distinct P).generator = Set.range P.generator :=
  GeneratingPresentation.ofIndexed_range P.generator P.span_eq

theorem distinct_graph {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) : (distinct P).graph = P.graph := by
  rw [distinct, GeneratingPresentation.ofIndexed_graph_eq]
  rfl

theorem distinct_injective {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) : Function.Injective (distinct P).generator := by
  letI : Fintype (Set.range P.generator) := Fintype.ofFinite _
  change Function.Injective (fun j : Fin (Fintype.card (Set.range P.generator)) =>
    ((Fintype.equivFin (Set.range P.generator)).symm j).val)
  exact Subtype.val_injective.comp (Fintype.equivFin (Set.range P.generator)).symm.injective

/-- Distinct active generators inject into the four local Pauli states on a
unit ball. The unit ball and its cardinality are actual graph invariants. -/
theorem participation_le_unit_patterns
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m))
    (hi : ∀ m, Function.Injective (P m).generator) (m : ℕ) (q : Fin (n m)) :
    participation (P m) q ≤ 4 ^ (unitBall (fun k => (P k).graph) m q).card := by
  let S := unitBall (fun k => (P k).graph) m q
  let f : {j // j ∈ activeIndices (P m) q} → (S → F2 × F2) :=
    fun j x => (((P m).generator j.val).1 x.val, ((P m).generator j.val).2 x.val)
  have support (j : {j // j ∈ activeIndices (P m) q}) :
      pauliSupport ((P m).generator j.val) ⊆ S := by
    apply generator_support_subset_unitBall P m j.val q
    simpa only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      pauliSupport] using j.property
  have outside (j : {j // j ∈ activeIndices (P m) q}) (x : Fin (n m))
      (hx : x ∉ S) : ((P m).generator j.val).1 x = 0 ∧
        ((P m).generator j.val).2 x = 0 := by
    have hn : ¬ nonidentityAt ((P m).generator j.val) x := by
      intro h
      apply hx
      apply support j
      simpa [pauliSupport] using h
    simpa [nonidentityAt] using hn
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply hi m
    apply Prod.ext
    · funext x
      by_cases hx : x ∈ S
      · exact congrArg Prod.fst (congrFun he ⟨x,hx⟩)
      · exact (outside i x hx).1.trans (outside j x hx).1.symm
    · funext x
      by_cases hx : x ∈ S
      · exact congrArg Prod.snd (congrFun he ⟨x,hx⟩)
      · exact (outside i x hx).2.trans (outside j x hx).2.symm
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [participation, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_prod, ZMod.card, show (2:ℕ)*2=4 by decide] using hcard

/-- Cover constants precede all layers, hence yield one participation constant.
Injectivity is a property of this chosen witness, never an input to beta0. -/
theorem bounded_participation_of_cover
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m))
    (hi : ∀ m, Function.Injective (P m).generator) {s : ℝ}
    (h : UniformCover n (fun m => (P m).graph) s) :
    ∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin (n m)), participation (P m) q ≤ K := by
  obtain ⟨D,hD,hunit⟩ := h.unitBall_card_bound
  refine ⟨4 ^ ⌈D⌉₊, by positivity, ?_⟩
  intro m q
  have hc : (unitBall (fun k => (P k).graph) m q).card ≤ ⌈D⌉₊ := by
    exact_mod_cast ((hunit m q).trans (Nat.le_ceil D))
  exact (participation_le_unit_patterns P hi m q).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 4) hc)

/-- Keep the full generator-value set and the EXACT graph, while constructing
an injectively indexed witness with uniform weight and participation bounds.
Redundant or infinite lists remain unrestricted in the separate infimum. -/
theorem full_range_witness_from_cover
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) {s : ℝ}
    (h : UniformCover n (fun m => (P m).graph) s) :
    ∃ Q : (m : ℕ) → GeneratingPresentation (C m),
      (∀ m, Set.range (Q m).generator = Set.range (P m).generator) ∧
      (∀ m, (Q m).graph = (P m).graph) ∧
      (∀ m, Function.Injective (Q m).generator) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ m (j : Fin (Q m).generatorCount),
        (pauliWeight ((Q m).generator j) : ℝ) ≤ D) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin (n m)), participation (Q m) q ≤ K) := by
  let Q := fun m => distinct (P m)
  have hgraph : (fun m => (Q m).graph) = (fun m => (P m).graph) := by
    funext m
    exact distinct_graph (P m)
  have hQ : UniformCover n (fun m => (Q m).graph) s := by rwa [hgraph]
  exact ⟨Q, fun m => distinct_range (P m), fun m => distinct_graph (P m),
    fun m => distinct_injective (P m), hQ.generator_weight_bound,
    bounded_participation_of_cover Q (fun m => distinct_injective (P m)) hQ⟩
end FractionalDimension.DistinctParticipation