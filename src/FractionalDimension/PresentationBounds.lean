import FractionalDimension.Stabilizer
import FractionalDimension.Covering

/-!
# Generator weight is a consequence of finite all-scale dimension

There is no weight filter on GeneratingPresentation. Every named generator
has clique support in its actual check graph, including redundant and mixed
Pauli generators. A uniform microscopic ball bound therefore bounds all
listed generator weights. Conversely, unbounded listed weights force the
extended-real uniform Assouad dimension to be top.
-/

namespace FractionalDimension

/-- The ordinary support of a binary Pauli, counting mixed sites once. -/
noncomputable def pauliSupport {n : ℕ} (p : Pauli n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (nonidentityAt p)

theorem pauliWeight_eq_support_card {n : ℕ} (p : Pauli n) :
    pauliWeight p = (pauliSupport p).card := rfl

/-- The support of a named generator lies in the unit ball at each support site. -/
theorem generator_support_subset_unitBall
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m))
    (m : ℕ) (j : Fin (P m).generatorCount) (q : Fin (n m))
    (hq : q ∈ pauliSupport ((P m).generator j)) :
    pauliSupport ((P m).generator j) ⊆ unitBall (fun a => (P a).graph) m q := by
  classical
  intro v hv
  have hqact : nonidentityAt ((P m).generator j) q := by
    simpa [pauliSupport] using hq
  have hvact : nonidentityAt ((P m).generator j) v := by
    simpa [pauliSupport] using hv
  by_cases hqv : q = v
  · subst v
    simp [unitBall, SimpleGraph.dist_self]
  · have hadj : (P m).graph.Adj q v := ⟨hqv, j, hqact, hvact⟩
    have hdist : (P m).graph.dist q v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    simp [unitBall, hdist]

/-- Finite all-scale covering dimension bounds every listed generator weight;
duplicates, redundant generators, identities and mixed Paulis are all included. -/
theorem UniformCover.generator_weight_bound
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    {P : (m : ℕ) → GeneratingPresentation (C m)} {s : ℝ}
    (h : UniformCover n (fun m => (P m).graph) s) :
    ∃ D : ℝ, 0 < D ∧ ∀ m (j : Fin (P m).generatorCount),
      (pauliWeight ((P m).generator j) : ℝ) ≤ D := by
  classical
  obtain ⟨D, hD, hunit⟩ := h.unitBall_card_bound
  refine ⟨D, hD, ?_⟩
  intro m j
  rw [pauliWeight_eq_support_card]
  by_cases hnonempty : (pauliSupport ((P m).generator j)).Nonempty
  · obtain ⟨q, hq⟩ := hnonempty
    have hcard := Finset.card_le_card
      (generator_support_subset_unitBall P m j q hq)
    have hreal : ((pauliSupport ((P m).generator j)).card : ℝ) ≤
        ((unitBall (fun a => (P a).graph) m q).card : ℝ) := by
      exact_mod_cast hcard
    exact hreal.trans (hunit m q)
  · have hempty : pauliSupport ((P m).generator j) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hnonempty
    simpa [hempty] using hD.le

/-- No real exponent is admissible when named generator weights are unbounded. -/
theorem not_uniformCover_of_unbounded_generator_weight
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    {P : (m : ℕ) → GeneratingPresentation (C m)}
    (hunbounded : ∀ D : ℝ, ∃ (m : ℕ) (j : Fin (P m).generatorCount),
      D < (pauliWeight ((P m).generator j) : ℝ))
    (s : ℝ) : ¬ UniformCover n (fun m => (P m).graph) s := by
  intro h
  obtain ⟨D, _, hbound⟩ := h.generator_weight_bound
  obtain ⟨m, j, hlarge⟩ := hunbounded D
  exact (not_lt_of_ge (hbound m j)) hlarge

/-- High-weight generators are admitted by the definition, and when their
weights are unbounded they force infinite uniform Assouad dimension. -/
theorem AssouadDim_eq_top_of_unbounded_generator_weight
    {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    {P : (m : ℕ) → GeneratingPresentation (C m)}
    (hunbounded : ∀ D : ℝ, ∃ (m : ℕ) (j : Fin (P m).generatorCount),
      D < (pauliWeight ((P m).generator j) : ℝ)) :
    AssouadDim n (fun m => (P m).graph) = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro d ⟨s, hs, rfl⟩
  exact (not_uniformCover_of_unbounded_generator_weight hunbounded s hs).elim

end FractionalDimension
