import SquareGridCleaning

namespace FractionalDimension.SquareGridCleaning
open Subdivision
open scoped BigOperators Classical

/-- Actual Hamming support, counted once per grid vertex. -/
noncomputable def support {A : Type*} [Fintype A] (f : A → F2) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => f a ≠ 0)

noncomputable def weight {A : Type*} [Fintype A] (f : A → F2) : ℕ := (support f).card

lemma weight_add_le {A : Type*} [Fintype A] (f g : A → F2) :
    weight (fun a => f a + g a) ≤ weight f + weight g := by
  classical
  apply le_trans (Finset.card_le_card (s := support (fun a => f a+g a))
    (t := support f ∪ support g) ?_) (Finset.card_union_le _ _)
  intro a ha
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union] at *
  by_contra h
  push_neg at h
  exact ha (by rw [h.1,h.2,add_zero])

/-- A finite incidence operator increases Hamming weight by at most its
maximum column support. This counts supports, not nonzero field sums. -/
lemma weight_incidence_le {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] (f : A → F2) (D : ℕ)
    (hD : ∀ a, (Finset.univ.filter (R a)).card ≤ D) :
    weight (fun b => ∑ a, if R a b then f a else 0) ≤ D * weight f := by
  classical
  let neighbors (a : A) : Finset B := Finset.univ.filter (R a)
  have hs : support (fun b => ∑ a, if R a b then f a else 0) ⊆
      (support f).biUnion neighbors := by
    intro b hb
    have hn : (∑ a, if R a b then f a else 0) ≠ 0 := (Finset.mem_filter.mp hb).2
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hr : R a b := by by_contra h; simp [h] at ha
    have hf : f a ≠ 0 := by simpa [hr] using ha
    apply Finset.mem_biUnion.mpr
    exact ⟨a,by simp [support,hf],by simp [neighbors,hr]⟩
  calc
    _ ≤ ((support f).biUnion neighbors).card := Finset.card_le_card hs
    _ ≤ ∑ a ∈ support f, (neighbors a).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ support f, D := Finset.sum_le_sum (fun a _ => hD a)
    _ = D * weight f := by simp [weight,Nat.mul_comm]

/-- Exactly the possible influence pairs in the explicit correction. -/
def PrefixInfluence {L : ℕ} (q p : Grid L) : Prop :=
  StrictInterior p ∧ gridLevel p.1 p.2=0 ∧
  q.1=p.1 ∧ (q.2 : ℕ)%2=1 ∧ (q.2 : ℕ)<p.2

lemma correction_incidence {L : ℕ} (w : Grid L → F2) (p : Grid L) :
    correction w p = ∑ q, if PrefixInfluence q p then w q else 0 := by
  classical
  unfold correction PrefixInfluence
  split_ifs with hp
  · apply Finset.sum_congr rfl
    intro q _
    simp only [hp.1,hp.2,true_and]
  · symm
    apply Finset.sum_eq_zero
    intro q _
    have h : ¬ (StrictInterior p ∧ gridLevel p.1 p.2=0 ∧
        q.1=p.1 ∧ (q.2 : ℕ)%2=1 ∧ (q.2 : ℕ)<p.2) := by tauto
    simp only [h,↓reduceIte]

lemma prefix_influence_card {L : ℕ} (hL : L%2=1) (q : Grid L) :
    (Finset.univ.filter (PrefixInfluence q)).card ≤ (L-1)/2 := by
  classical
  have hh : (Finset.univ.filter (PrefixInfluence q)).card ≤
      (Finset.range ((L-1)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Grid L => (p.2 : ℕ)/2-1)
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      have hv := (gridLevel_zero_iff _ _).mp h.2.1
      rcases h.1 with ⟨hp0,hpL0,hp1,hpL1⟩
      apply Finset.mem_range.mpr
      change (p.2 : ℕ)/2-1 < (L-1)/2
      omega
    · intro p hp r hr he
      have h := (Finset.mem_filter.mp hp).2
      have j := (Finset.mem_filter.mp hr).2
      have hv := (gridLevel_zero_iff _ _).mp h.2.1
      have jv := (gridLevel_zero_iff _ _).mp j.2.1
      change (p.2 : ℕ)/2-1 = (r.2 : ℕ)/2-1 at he
      apply Prod.ext
      · exact h.2.2.1.symm.trans j.2.2.1
      · apply Fin.ext
        rcases h.1 with ⟨_,_,hp1,_⟩
        rcases j.1 with ⟨_,_,hr1,_⟩
        omega
  simpa using hh

/-- The prefix correction has at most k copies per nonzero vertical datum. -/
theorem weight_correction_le {L : ℕ} (hL : L%2=1) (w : Grid L → F2) :
    weight (correction w) ≤ ((L-1)/2) * weight w := by
  classical
  have he : correction w = fun p => ∑ q, if PrefixInfluence q p then w q else 0 :=
    funext (correction_incidence w)
  rw [he]
  exact weight_incidence_le PrefixInfluence w _ (prefix_influence_card hL)

/-- Label each actual grid neighbor by its one of four directions. -/
def direction {L : ℕ} (p q : Grid L) : ℕ :=
  if (p.1 : ℕ)+1=q.1 then 0 else
  if (q.1 : ℕ)+1=p.1 then 1 else
  if (p.2 : ℕ)+1=q.2 then 2 else 3

lemma neighbor_card_le_four {L : ℕ} (p : Grid L) :
    (Finset.univ.filter (gridAdj p)).card ≤ 4 := by
  classical
  have hh : (Finset.univ.filter (gridAdj p)).card ≤ (Finset.range 4).card := by
    apply Finset.card_le_card_of_injOn (direction p)
    · intro q _
      apply Finset.mem_range.mpr
      change direction p q < 4
      unfold direction
      split_ifs <;> omega
    · intro q hq r hr he
      have hq' := (Finset.mem_filter.mp hq).2
      have hr' := (Finset.mem_filter.mp hr).2
      simp only [gridAdj,near,Fin.ext_iff] at hq' hr'
      change direction p q = direction p r at he
      apply Prod.ext <;> apply Fin.ext
      all_goals unfold direction at he
      all_goals split_ifs at he <;> omega
  simpa using hh

/-- The actual grid coboundary has degree at most four, including endpoints. -/
theorem weight_delta_le {L : ℕ} (c : Grid L → F2) :
    weight (delta c) ≤ 4 * weight c := by
  exact weight_incidence_le gridAdj c 4 neighbor_card_le_four

/-- The O(L) single-face bound; this is not a uniform global LLWH bound. -/
theorem weight_cleaned_le {L : ℕ} (hL : L%2=1) (w : Grid L → F2) :
    weight (fun q => w q + delta (correction w) q) ≤ (2*L-1)*weight w := by
  calc
    _ ≤ weight w + weight (delta (correction w)) := weight_add_le _ _
    _ ≤ weight w + 4*weight (correction w) := Nat.add_le_add_left (weight_delta_le _) _
    _ ≤ weight w + 4*(((L-1)/2)*weight w) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 4 (weight_correction_le hL w)) _
    _ = (2*L-1)*weight w := by
      have he : 1+4*((L-1)/2)=2*L-1 := by omega
      calc
        _ = (1+4*((L-1)/2))*weight w := by ring
        _ = _ := by rw [he]

end FractionalDimension.SquareGridCleaning
