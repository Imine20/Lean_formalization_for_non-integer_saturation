import FractionalDimension.ParameterAmplification

set_option maxHeartbeats 2000000
namespace FractionalDimension.ParameterRecipes
open scoped BigOperators
open CongruenceExpanders WideWordOccurrences ParameterAuxiliary
noncomputable section

/-- Identity padding is removed from the actual original-letter recipe. -/
def erase {I : Type*} {pad : ℕ} (w : List (I ⊕ Fin pad)) : List I :=
  w.filterMap (Sum.elim some (fun _ => none))

theorem erase_eval {I G : Type*} [Group G] (a : I → G) (pad : ℕ)
    (w : List (I ⊕ Fin pad)) :
    wordEval a (erase w) = wordEval (ParameterPadding.labels a pad) w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [erase, ParameterPadding.labels] at ih
    cases j <;> simp [erase, List.filterMap_cons, ParameterPadding.labels, wordEval_cons, ih]

theorem erase_length {I : Type*} {pad : ℕ} (w : List (I ⊕ Fin pad)) :
    (erase w).length = w.countP Sum.isLeft := by
  induction w with
  | nil => rfl
  | cons j w ih => cases j <;> simp [erase, List.filterMap_cons, List.countP_cons, ← ih]

variable {I : Type*} [Fintype I] [Nonempty I]
  {h pad s q v : ℕ} [NeZero s]

def positive (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ)
    (p : Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
      (J := Fin (2^v)) (s := s) N) : List I :=
  erase (prepoweredSource q e t N p)

/-- Signed original occurrences, with the actual reverse-and-invert convention. -/
def source (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) :
    (Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
      (J := Fin (2^v)) (s := s) N ⊕
     Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
      (J := Fin (2^v)) (s := s) N) → List (I ⊕ I) :=
  Sum.elim (fun p => (positive e t N p).map Sum.inl)
    (fun p => (positive e t N p).reverse.map Sum.inr)

 theorem positive_eval {G : Type*} [Group G] [Fintype G] (a : I → G)
    (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    wordEval a (positive e t N p) =
      wordLabels WideCompleteOuter.rotation t
        (fun d => powerLabels (ParameterPadding.labels a pad) q (e d)) 0 N p := by
  rw [positive, erase_eval, prepoweredSource_eval]

 theorem source_eval {G : Type*} [Group G] [Fintype G] (a : I → G)
    (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    wordEval (symmetrize a) (source e t N p) =
      symmetrize (wordLabels WideCompleteOuter.rotation t
        (fun d => powerLabels (ParameterPadding.labels a pad) q (e d)) 0 N) p := by
  have hp (w : List I) : wordEval (symmetrize a) (w.map Sum.inl) = wordEval a w := by
    simp [wordEval, List.map_map, symmetrize]
  cases p with
  | inl p => exact (hp _).trans (positive_eval a e t N p)
  | inr p =>
    have hi := wordEval_inverse (symmetrize a) (symmetrizeInverse a)
      ((positive e t N p).map Sum.inl)
    have he : ((positive e t N p).map Sum.inl).reverse.map
        (symmetrizeInverse a).pairing = (positive e t N p).reverse.map Sum.inr := by
      simp [symmetrizeInverse, List.map_reverse, List.map_map]
    rw [he, hp, positive_eval] at hi
    exact hi

 theorem degree (N : ℕ) :
    Fintype.card (Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
      (J := Fin (2^v)) (s := s) N ⊕
      Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
      (J := Fin (2^v)) (s := s) N) =
        2^ (1+h*q*(s+1)+v*N) := by
  rw [WideCompleteOuter.complete_degree_power_two (h*q) v N
    (card_bitGroup _) (Fintype.card_fin _)]

/-- Every inverse occurrence is the other copy of the same path. -/
theorem source_inverse (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    source e t N (Sum.swap p) = ((source e t N p).reverse.map Sum.swap) := by
  cases p <;> simp [source, List.map_reverse, List.map_map]

/-- Exact integer length after removing identities; no bound hides padding. -/
theorem source_length (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    (source e t N p).length =
      (prepoweredSource q e t N (Sum.elim id id p)).countP Sum.isLeft := by
  cases p <;> simp [source, positive, erase_length]

/-- The un-erased occurrence word has exactly q letters per visited vertex. -/
theorem padded_length (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    (prepoweredSource q e t N p).length = (N+1)*q :=
  prepoweredSource_length q e t N p

/-- Literal finite integer encoding of the signed original occurrence alphabet. -/
def signedIndex (I : Type*) [Fintype I] : I ⊕ I ≃ Fin (Fintype.card I+Fintype.card I) :=
  (Equiv.sumCongr (Fintype.equivFin I) (Fintype.equivFin I)).trans finSumFinEquiv

def integerSource (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :=
  (source e t N p).map (signedIndex I)

def integerInverse (j : Fin (Fintype.card I+Fintype.card I)) :
    Fin (Fintype.card I+Fintype.card I) :=
  signedIndex I (Sum.swap ((signedIndex I).symm j))

theorem integerInverse_involutive : Function.Involutive (integerInverse (I := I)) := by
  intro j
  simp [integerInverse]

theorem integerSource_inverse (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    integerSource e t N (Sum.swap p) =
      (integerSource e t N p).reverse.map integerInverse := by
  simp [integerSource, source_inverse, List.map_reverse, List.map_map,
    Function.comp_def, integerInverse]

theorem integerSource_eval {G : Type*} [Group G] [Fintype G] (a : I → G)
    (e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q)
    (t : Fin (2^v) → Fin s → BitGroup (h*q)) (N : ℕ) (p) :
    wordEval (fun j => symmetrize a ((signedIndex I).symm j)) (integerSource e t N p) =
      symmetrize (wordLabels WideCompleteOuter.rotation t
        (fun d => powerLabels (ParameterPadding.labels a pad) q (e d)) 0 N) p := by
  have he : wordEval (fun j => symmetrize a ((signedIndex I).symm j))
      (integerSource e t N p) = wordEval (symmetrize a) (source e t N p) := by
    simp [integerSource, wordEval, List.map_map, Function.comp_def]
  rw [he, source_eval]

end
end FractionalDimension.ParameterRecipes
