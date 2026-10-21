import FractionalDimension.WideCompleteOuter
import FractionalDimension.CayleyWords

namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement
noncomputable section

universe u
/-- Chronological auxiliary occurrences: the newest label is the first component. -/
def Labels (J : Type u) : ℕ → Type u :=
  Nat.rec (ULift Unit) (fun _ prev => J × prev)

instance labelsFintype {J : Type*} [Fintype J] (n : ℕ) : Fintype (Labels J n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (ULift Unit))
  | succ n ih => letI := ih
                 exact inferInstanceAs (Fintype (J × Labels J n))

instance labelsNonempty {J : Type*} [Nonempty J] (n : ℕ) : Nonempty (Labels J n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty (ULift Unit))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Nonempty (J × Labels J n))

@[simp] theorem labels_card {J : Type*} [Fintype J] (n : ℕ) :
    Fintype.card (Labels J n) = Fintype.card J ^ n := by
  induction n with
  | zero =>
    calc
      Fintype.card (Labels J 0) = Fintype.card Unit :=
        Fintype.card_congr (Equiv.ulift : Labels J 0 ≃ Unit)
      _ = Fintype.card J ^ 0 := by simp
  | succ n ih =>
    change Fintype.card (J × Labels J n) = _
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

section Expansion
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

/-- Ordered occurrence product. No commutation or generator-image quotient. -/
def ordered (T : ℕ → J → E →L[ℝ] E) (r : ℕ) :
    (n : ℕ) → Labels J n → E →L[ℝ] E
  := Nat.rec (motive := fun n => Labels J n → E →L[ℝ] E)
    (fun _ => ContinuousLinearMap.id ℝ E)
    (fun n prev p => (T (r+n) p.1).comp (prev p.2))

def averaged (T : ℕ → J → E →L[ℝ] E) (i : ℕ) : E →L[ℝ] E :=
  (Fintype.card J : ℝ)⁻¹ • ∑ j, T i j

/-- Exact product expansion for all lengths, including repeated blocks. -/
theorem evolve_occurrences (T : ℕ → J → E →L[ℝ] E) (r n : ℕ) :
    evolve (averaged T) r n =
      ((Fintype.card J : ℝ)⁻¹ ^ n) • ∑ w : Labels J n, ordered T r n w := by
  induction n with
  | zero =>
    change ContinuousLinearMap.id ℝ E =
      ((Fintype.card J : ℝ)⁻¹ ^ 0) •
        ∑ _w : Labels J 0, ContinuousLinearMap.id ℝ E
    simp only [pow_zero, one_smul, Finset.sum_const, Finset.card_univ,
      labels_card, one_nsmul]
  | succ n ih =>
    simp only [evolve, averaged, ih, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    change _ = _ • ∑ w : J × Labels J n,
      (T (r+n) w.1).comp (ordered T r n w.2)
    rw [Fintype.sum_prod_type]
    simp only [ordered, ← ContinuousLinearMap.mul_def, Finset.sum_mul, Finset.mul_sum]
    rw [pow_succ]
    congr 1
    exact Finset.sum_comm
end Expansion

section Actual
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Actual auxiliary pullback for a single label; forward basis motion is t_j. -/
def auxiliaryEquiv (t : J → Fin s → D) (j : J) :
    ((X × K) × (Fin s → D)) ≃ ((X × K) × (Fin s → D)) :=
  (Equiv.refl (X × K)).prodCongr (Equiv.mulLeft ((t j)⁻¹))

/-- Deterministic occurrence of the frozen R F A factor, in precisely that order. -/
def step (R : OuterRotation X D) (t : J → Fin s → D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (i : ℕ) (j : J) :=
  (permutationOperator (liftedRotation (K := K) R
    ⟨i % s, Nat.mod_lt _ (NeZero.pos s)⟩)).comp
    ((fiberOperator F hF).comp (permutationOperator (auxiliaryEquiv (X := X) t j)))

/-- Auxiliary occurrence average, not an assumed expectation certificate. -/
theorem auxiliary_sum (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) :
    auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl =
      (Fintype.card J : ℝ)⁻¹ • ∑ j, permutationOperator (auxiliaryEquiv (X := X) (K := K) t j) := by
  ext v p
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    euclidean_sum_apply]
  change (Fintype.card J : ℝ)⁻¹ * (∑ j, v (p.1, (t j)⁻¹ * p.2)) = _
  rw [PiLp.smul_apply, euclidean_sum_apply]
  rfl

theorem wide_eq_average (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    wideOperator R t l h hl F hF = averaged (step R t F hF) := by
  funext i
  unfold wideOperator averaged step
  rw [auxiliary_sum]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_finset_sum]

/-- All actual factors expanded over the exact chronological label occurrences. -/
theorem actual_evolve_occurrences (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r N : ℕ) :
    evolve (wideOperator R t l h hl F hF) r N =
      ((Fintype.card J : ℝ)⁻¹ ^ N) •
        ∑ w : Labels J N, ordered (step R t F hF) r N w := by
  rw [wide_eq_average]
  exact evolve_occurrences _ _ _

/-- Starting vertex and cloud occurrences are retained, even when words coincide. -/
abbrev Occurrences (N : ℕ) := (X × (Fin s → D)) × Labels J N

@[simp] theorem occurrences_card (N : ℕ) :
    Fintype.card (Occurrences (X := X) (D := D) (J := J) (s := s) N) =
      Fintype.card X * Fintype.card D ^ s * Fintype.card J ^ N := by
  simp [Occurrences, Fintype.card_prod, Fintype.card_fun, labels_card]
end Actual
end
end FractionalDimension.WideWordOccurrences
