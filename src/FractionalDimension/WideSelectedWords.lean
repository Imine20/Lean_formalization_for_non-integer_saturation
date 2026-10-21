import FractionalDimension.WideCayleySelected

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement CongruenceExpanders
noncomputable section
variable {X D J G I : Type*} [Fintype X] [Nonempty X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype G] [Group G] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Actual original-generator word recipe, independent of the quotient group. -/
def sourcePath (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (r : ℕ) : (N : ℕ) → Labels J N → (X × (Fin s → D)) → List I
  := Nat.rec (motive := fun n => Labels J n → (X × (Fin s → D)) → List I)
    (fun _ _ => [])
    (fun n prev w z =>
      let q := predecessor R t (r+n) w.1 z
      prev w.2 q ++ a q.1)

def sourceWord (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (r N : ℕ)
    (p : Occurrences (X := X) (D := D) (J := J) (s := s) N) : List I :=
  sourcePath R t a r N p.2 p.1 ++ a p.1.1

/-- All quotient evaluations use exactly the same integral source word. -/
theorem sourcePath_eval (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (b : I → G) (r N : ℕ) (w : Labels J N)
    (z : X × (Fin s → D)) :
    wordEval b (sourcePath R t a r N w z) =
      selectedValue R t (fun x => wordEval b (a x)) r N w z := by
  induction N generalizing z with
  | zero => rfl
  | succ n ih =>
    change wordEval b (sourcePath R t a r n w.2 _ ++ _) = _
    rw [wordEval_append, ih]
    rfl

theorem sourceWord_eval (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (b : I → G) (r N : ℕ)
    (p : Occurrences (X := X) (D := D) (J := J) (s := s) N) :
    wordEval b (sourceWord R t a r N p) =
      wordLabels R t (fun x => wordEval b (a x)) r N p := by
  rw [sourceWord, wordEval_append, sourcePath_eval]
  rfl

theorem sourcePath_length (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (L : ℕ) (ha : ∀ x, (a x).length = L)
    (r N : ℕ) (w : Labels J N) (z : X × (Fin s → D)) :
    (sourcePath R t a r N w z).length = N * L := by
  induction N generalizing z with
  | zero => simp [sourcePath]
  | succ n ih =>
    change (sourcePath R t a r n w.2 _ ++ _).length = _
    rw [List.length_append, ih, ha, Nat.succ_mul]

theorem sourceWord_length (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (L : ℕ) (ha : ∀ x, (a x).length = L)
    (r N : ℕ) (p : Occurrences (X := X) (D := D) (J := J) (s := s) N) :
    (sourceWord R t a r N p).length = (N+1)*L := by
  rw [sourceWord, List.length_append, sourcePath_length R t a L ha, ha, Nat.add_mul,
    Nat.one_mul]

/-- Doubling retains every path occurrence, and adds its actual inverse. -/
theorem doubled_card (N : ℕ) :
    Fintype.card (Occurrences (X := X) (D := D) (J := J) (s := s) N ⊕
      Occurrences (X := X) (D := D) (J := J) (s := s) N) =
      2 * (Fintype.card X * Fintype.card D ^ s * Fintype.card J ^ N) := by
  rw [Fintype.card_sum, occurrences_card]
  omega

def doubledInverse (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G) (r N : ℕ) :
    InverseLabels (symmetrize (wordLabels R t a r N)) := symmetrizeInverse _

/-- Normalized inverse doubling costs no spectral factor; degree is doubled. -/
theorem normalized_symmetrize {W : Type*} [Fintype W] [Nonempty W]
    (a : W → G) (l : ℝ) (h : GKDistance.SpectralBound (normalizedAdj a) l) :
    GKDistance.SpectralBound (normalizedAdj (symmetrize a)) l := by
  apply (normalized_iff _ l).mpr
  have hh := symmetrize_spectral a ((normalized_iff a l).mp h)
  simpa only [Fintype.card_sum, Nat.cast_add, two_mul, add_mul] using hh
end
end FractionalDimension.WideWordOccurrences
