import FractionalDimension.CayleyReplication

/-! Uniform finite occurrence labels for a whole Cayley tower. The finite
coordinate equivalences and inverse permutations are chosen once, before the
layer index. Repetition retains every original group element and multiplies
the actual adjacency operators by its exact multiplicity. -/
namespace FractionalDimension.GKDistance

/-- Conjugate a fixed inverse-label equivalence into a fixed new coordinate type. -/
def occurrenceInverseReindex {I K : Type*} (e : K≃I) (p : I≃I) : K≃K :=
  e.trans (p.trans e.symm)

section Reindex
variable {G I J K T : Type*} [Group G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype T]

omit [Fintype G] [Fintype J] [Fintype T] in
/-- Bijection of occurrence labels preserves the exact unnormalized left operator. -/
theorem leftAdj_occurrenceReindex (e : K≃I) (a : I→G) :
    leftAdj (fun k => a (e k)) = leftAdj a := by
  funext f g
  exact e.sum_comp (fun i => f (a i*g))

omit [Fintype G] [Fintype I] [Fintype K] in
/-- The same exact identity for right multiplication, retaining its orientation. -/
theorem rightAdj_occurrenceReindex (e : T≃J) (b : J→G) :
    rightAdj (fun t => b (e t)) = rightAdj b := by
  funext f g
  exact e.sum_comp (fun j => f (g*b j))

/-- Real spectral, inverse and cardinality inputs transport through fixed label bijections. -/
theorem cayleyExpansion_occurrenceReindex
    (eI : K≃I) (eJ : T≃J) (a : I→G) (b : J→G) (p : I≃I) (q : J≃J)
    (D : ℕ) (la lb : ℝ) (C : CayleyExpansionInputs a b p q D la lb) :
    CayleyExpansionInputs (fun k => a (eI k)) (fun t => b (eJ t))
      (occurrenceInverseReindex eI p) (occurrenceInverseReindex eJ q) D la lb where
  cardA := (Fintype.card_congr eI).trans C.cardA
  cardB := (Fintype.card_congr eJ).trans C.cardB
  inverseA := by intro i; simpa [occurrenceInverseReindex] using C.inverseA (eI i)
  inverseB := by intro j; simpa [occurrenceInverseReindex] using C.inverseB (eJ j)
  involutionA := by
    intro i
    apply eI.injective
    simpa [occurrenceInverseReindex] using C.involutionA (eI i)
  involutionB := by
    intro j
    apply eJ.injective
    simpa [occurrenceInverseReindex] using C.involutionB (eJ j)
  spectralA := by rw [leftAdj_occurrenceReindex]; exact C.spectralA
  spectralB := by rw [rightAdj_occurrenceReindex]; exact C.spectralB
end Reindex

/-- Choose fixed finite labels and fixed inverse permutations for an entire
family after exact repetition. The m=0 cardinality proofs fix both coordinate
bijections once; they do not choose new permutations separately at each layer. -/
theorem repeat_cayley_family_to_fin
    {G : ℕ→Type*} [∀ m, Group (G m)] [∀ m, Fintype (G m)]
    {I J : Type*} [Fintype I] [Fintype J]
    (multiplicity D : ℕ) (a : (m : ℕ)→I→G m) (b : (m : ℕ)→J→G m)
    (p : I≃I) (q : J≃J) (la lb : ℝ)
    (C : ∀ m, CayleyExpansionInputs (a m) (b m) p q D la lb) :
    ∃ af : (m : ℕ)→Fin (multiplicity*D)→G m,
    ∃ bf : (m : ℕ)→Fin (multiplicity*D)→G m,
    ∃ pf qf : Fin (multiplicity*D)≃Fin (multiplicity*D),
      (∀ m, CayleyExpansionInputs (af m) (bf m) pf qf (multiplicity*D)
        ((multiplicity:ℝ)*la) ((multiplicity:ℝ)*lb)) ∧
      (∀ m f g, leftAdj (af m) f g = (multiplicity:ℝ)*leftAdj (a m) f g) ∧
      (∀ m f g, rightAdj (bf m) f g = (multiplicity:ℝ)*rightAdj (b m) f g) := by
  classical
  let eI : Fin (multiplicity*D)≃(Fin multiplicity×I) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, (C 0).cardA])
  let eJ : Fin (multiplicity*D)≃(Fin multiplicity×J) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, (C 0).cardB])
  let af : (m : ℕ)→Fin (multiplicity*D)→G m := fun m i => repeatOccurrences multiplicity (a m) (eI i)
  let bf : (m : ℕ)→Fin (multiplicity*D)→G m := fun m j => repeatOccurrences multiplicity (b m) (eJ j)
  refine ⟨af, bf, occurrenceInverseReindex eI (repeatInverse multiplicity p),
    occurrenceInverseReindex eJ (repeatInverse multiplicity q), ?_, ?_, ?_⟩
  · intro m
    exact cayleyExpansion_occurrenceReindex eI eJ _ _ _ _ _ _ _
      (cayleyExpansion_repeat multiplicity (a m) (b m) p q D la lb (C m))
  · intro m f g
    change leftAdj (fun i => repeatOccurrences multiplicity (a m) (eI i)) f g = _
    rw [leftAdj_occurrenceReindex, leftAdj_repeatOccurrences]
  · intro m f g
    change rightAdj (fun j => repeatOccurrences multiplicity (b m) (eJ j)) f g = _
    rw [rightAdj_occurrenceReindex, rightAdj_repeatOccurrences]
end FractionalDimension.GKDistance
