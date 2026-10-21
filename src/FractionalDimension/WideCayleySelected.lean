import FractionalDimension.WideSelectedEndpoints

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement WideCompression CongruenceExpanders
noncomputable section
variable {X D J G : Type*} [Fintype X] [Nonempty X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype G] [Group G] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Actual regular representation, with no assumed expectation certificate. -/
def regular (a : X → G) (x : X) : EuclideanSpace ℝ G →L[ℝ] EuclideanSpace ℝ G :=
  permutationOperator (Equiv.mulLeft (a x))

theorem regular_norm (a : X → G) (x : X) : ‖regular a x‖ ≤ 1 :=
  permutationOperator_norm _

/-- The selected word in its noncommutative multiplication order. -/
def selectedValue (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G) (r : ℕ) :
    (N : ℕ) → Labels J N → (X × (Fin s → D)) → G
  := Nat.rec (motive := fun n => Labels J n → (X × (Fin s → D)) → G)
    (fun _ _ => 1)
    (fun n prev w z =>
      let q := predecessor R t (r+n) w.1 z
      prev w.2 q * a q.1)

theorem selected_regular (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G)
    (r N : ℕ) (w : Labels J N) (z : X × (Fin s → D))
    (f : EuclideanSpace ℝ G) (g : G) :
    selected R t (regular a) r N w z f g = f (selectedValue R t a r N w z * g) := by
  induction N generalizing z g with
  | zero => change f g = f (1 * g)
            rw [one_mul]
  | succ n ih =>
    change selected R t (regular a) r n w.2 (predecessor R t (r+n) w.1 z) f
      (a (predecessor R t (r+n) w.1 z).1 * g) = _
    rw [ih]
    change f (_ * (_ * g)) = f ((_ * _) * g)
    rw [mul_assoc]
    rfl

/-- N transitions, N+1 original vertex words, with no deduplication. -/
def wordLabels (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G)
    (r N : ℕ) : Occurrences (X := X) (D := D) (J := J) (s := s) N → G :=
  fun p => selectedValue R t a r N p.2 p.1 * a p.1.1

/-- The selected occurrence average is exactly the true normalized Cayley adjacency. -/
theorem normalizedAdj_selected (R : OuterRotation X D) (t : J → Fin s → D)
    (a : X → G) (r N : ℕ) (f : EuclideanSpace ℝ G) (g : G) :
    normalizedAdj (wordLabels R t a r N) (fun g => f g) g =
      selectedAverage R t (regular a) r N f g := by
  have hc : (Fintype.card (Occurrences (X := X) (D := D) (J := J) (s := s) N) : ℝ) =
      (Fintype.card (X × (Fin s → D)) : ℝ) * (Fintype.card J : ℝ)^N := by
    simp [Occurrences, Fintype.card_prod, labels_card]
  change (Fintype.card (Occurrences (X := X) (D := D) (J := J) (s := s) N) : ℝ)⁻¹ *
    (∑ p : (X × (Fin s → D)) × Labels J N,
      f ((selectedValue R t a r N p.2 p.1 * a p.1.1) * g)) = _
  rw [hc, Fintype.sum_prod_type]
  simp only [selectedAverage, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, PiLp.smul_apply, euclidean_sum_apply,
    ContinuousLinearMap.comp_apply]
  change _ = _ * ∑ z : X × (Fin s → D), ∑ w : Labels J N,
    selected R t (regular a) r N w z f (a z.1 * g)
  simp only [selected_regular]
  have hs : (∑ z : X × (Fin s → D), ∑ w : Labels J N,
      f ((selectedValue R t a r N w z * a z.1) * g)) =
      ∑ z : X × (Fin s → D), ∑ w : Labels J N,
      f (selectedValue R t a r N w z * (a z.1 * g)) := by
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_assoc]
  rw [hs]
  simp only [mul_inv_rev, inv_pow]
  ring

/-- Concrete word adjacency equals the normalized finite operator product with
its additional terminal fiber. -/
theorem normalizedAdj_operator (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (a : X → G) (r N : ℕ) (f : EuclideanSpace ℝ G) (g : G) :
    normalizedAdj (wordLabels R t a r N) (fun g => f g) g =
      endpointExtract (fiberOperator (regular a) (regular_norm a)
        (evolve (wideOperator R t l h hl (regular a) (regular_norm a)) r N
          (endpointEmbed f))) g := by
  rw [normalizedAdj_selected, selectedAverage_eq_operator R t l h hl _ (regular_norm a)]
  rfl
end
end FractionalDimension.WideWordOccurrences
