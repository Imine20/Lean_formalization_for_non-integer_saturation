import FractionalDimension.WideCompleteBounds
namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement CongruenceExpanders
noncomputable section
variable {X D J I G : Type*} [Fintype X] [Nonempty X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype I] [Fintype G] [Group G] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Follow every actual predecessor, retaining the fixed chronological label tuple. -/
def pathEquiv (R : OuterRotation X D) (t : J → Fin s → D) (r : ℕ) :
    (N : ℕ) → Labels J N → (X × (Fin s → D)) ≃ (X × (Fin s → D))
  := Nat.rec (motive := fun n => Labels J n →
      (X × (Fin s → D)) ≃ (X × (Fin s → D)))
    (fun _ => Equiv.refl _)
    (fun n prev w => (predecessorEquiv R t (r+n) w.1).trans (prev w.2))

/-- Change from uniform terminal-state labels to uniform initial-state labels.
The auxiliary labels are retained exactly, including equal-valued occurrences. -/
def initialEndpointBijection (R : OuterRotation X D) (t : J → Fin s → D) (r N : ℕ) :
    Occurrences (X := X) (D := D) (J := J) (s := s) N ≃
      Occurrences (X := X) (D := D) (J := J) (s := s) N where
  toFun p := (pathEquiv R t r N p.2 p.1,p.2)
  invFun p := ((pathEquiv R t r N p.2).symm p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem initialEndpoint_sum (R : OuterRotation X D) (t : J → Fin s → D)
    (r N : ℕ) (f : Occurrences (X := X) (D := D) (J := J) (s := s) N → ℝ) :
    (∑ p, f (initialEndpointBijection R t r N p)) = ∑ p, f p :=
  Equiv.sum_comp _ _

/-- Original label inversion acts on the actual source list, reversing its order. -/
def doubledSource (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (b : I → G) (hb : InverseLabels b) (r N : ℕ) :
    (Occurrences (X := X) (D := D) (J := J) (s := s) N ⊕
      Occurrences (X := X) (D := D) (J := J) (s := s) N) → List I :=
  Sum.elim (sourceWord R t a r N)
    (fun p => (sourceWord R t a r N p).reverse.map hb.pairing)

theorem doubledSource_eval (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → List I) (b : I → G) (hb : InverseLabels b) (r N : ℕ)
    (p : Occurrences (X := X) (D := D) (J := J) (s := s) N ⊕
      Occurrences (X := X) (D := D) (J := J) (s := s) N) :
    wordEval b (doubledSource R t a b hb r N p) =
      symmetrize (wordLabels R t (fun x => wordEval b (a x)) r N) p := by
  cases p with
  | inl p => exact sourceWord_eval R t a b r N p
  | inr p =>
    change wordEval b ((sourceWord R t a r N p).reverse.map hb.pairing) = _
    rw [wordEval_inverse b hb, sourceWord_eval]
    rfl
end
end FractionalDimension.WideWordOccurrences
