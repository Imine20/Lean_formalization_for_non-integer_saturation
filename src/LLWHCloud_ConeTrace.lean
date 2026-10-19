import LLWHCloud_RectangleTrace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FractionalDimension.ConeTrace
open SquareGridCleaning RectangleTrace
open scoped BigOperators Classical

/-- Right, left, top, bottom, in that order. Each corner has its actual
side multiplicity, including all four coincident entries when m=0. -/
def trace4 {m : ℕ} (h : CheckGrid m → F2) (p : Fin 4 × Fin (m+1)) : F2 :=
  ![fun k => h (Fin.last m,k), fun k => h (0,k),
    fun k => h (k,Fin.last m), fun k => h (k,0)] p.1 p.2

lemma weight_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → F2) :
    weight f = ∑ a, weight (fun b => f (a,b)) := by
  classical
  simp only [weight, support, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma weight_trace4 {m : ℕ} (h : CheckGrid m → F2) :
    weight (trace4 h) = weight (fun k => h (Fin.last m,k)) +
      weight (fun k => h (0,k)) + weight (fun k => h (k,Fin.last m)) +
      weight (fun k => h (k,0)) := by
  rw [weight_prod]
  simp [trace4, Fin.sum_univ_succ, Nat.add_assoc]

lemma cross_nonzero {m : ℕ} (h : CheckGrid m → F2)
    (a c : Fin (m+1)) (ha : a ∉ badCols h) (hc : c ∉ badRows h)
    (i j : Fin (m+1)) (hn : h (i,j) + h (a,c) ≠ 0) :
    j ∈ badRows h ∧ i ∈ badCols h := by
  constructor
  · by_contra hj
    apply hn
    have he : h (i,j) = h (a,c) :=
      (good_row_constant h j hj i a).trans (good_col_constant h a ha j c)
    rw [he, twice]
  · by_contra hi
    apply hn
    have he : h (i,j) = h (a,c) :=
      (good_col_constant h i hi j c).trans (good_row_constant h c hc i a)
    rw [he, twice]

lemma cross_trace4 {m : ℕ} (h : CheckGrid m → F2)
    (a c : Fin (m+1)) (ha : a ∉ badCols h) (hc : c ∉ badRows h) :
    weight (trace4 (fun p => h p + h (a,c))) ≤ 2 * weight (gradient h) := by
  have row (i : Fin (m+1)) :
      weight (fun j => h (i,j) + h (a,c)) ≤ (badRows h).card :=
    weight_le_of_support_subset _ _ (fun j hj => (cross_nonzero h a c ha hc i j hj).1)
  have col (j : Fin (m+1)) :
      weight (fun i => h (i,j) + h (a,c)) ≤ (badCols h).card :=
    weight_le_of_support_subset _ _ (fun i hi => (cross_nonzero h a c ha hc i j hi).2)
  rw [weight_trace4]
  have eg : weight (gradient h) = weight (horizontal h) + weight (vertical h) :=
    weight_sum _ _
  have r0 := row 0
  have r1 := row (Fin.last m)
  have c0 := col 0
  have c1 := col (Fin.last m)
  have hr := badRows_card h
  have hc' := badCols_card h
  omega

/-- Simultaneous actual volume and four-side trace bounds, with one scalar. -/
theorem exists_shift_bounds (m : ℕ) (h : CheckGrid m → F2) :
    ∃ b : F2,
      weight (fun p => h p + b) ≤ (m+1) * weight (gradient h) ∧
      weight (trace4 (fun p => h p + b)) ≤ 4 * weight (gradient h) := by
  by_cases he : m+1 ≤ weight (gradient h)
  · refine ⟨0, (large_gradient h he).1, ?_⟩
    exact (weight_le_card _).trans (by
      simpa using Nat.mul_le_mul_left 4 he)
  · have eg : weight (gradient h) = weight (horizontal h) + weight (vertical h) :=
      weight_sum _ _
    have hr := badRows_card h
    have hv := badCols_card h
    obtain ⟨c,hc⟩ := exists_good (badRows h) (by omega)
    obtain ⟨a,ha⟩ := exists_good (badCols h) (by omega)
    refine ⟨h (a,c), (good_cross_bounds h a c ha hc).1, ?_⟩
    exact (cross_trace4 h a c ha hc).trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))

/-- Equality along actual adjacent edges propagates by induction on a walk. -/
lemma walk_eq_of_adj_eq {A B : Type*} {G : SimpleGraph A} (v : A → B)
    (he : ∀ f g, G.Adj f g → v f = v g) {f g : A} (p : G.Walk f g) :
    v f = v g := by
  induction p with
  | nil => rfl
  | @cons u v' w ha p ih => exact (he u v' ha).trans ih

/-- A nonconstant assignment on a connected graph differs across some actual
edge. No path length or congestion estimate is an input. -/
lemma constant_or_adj_ne {A B : Type*} (G : SimpleGraph A) (hg : G.Connected)
    (v : A → B) :
    (∃ b, ∀ f, v f = b) ∨ ∃ f g, G.Adj f g ∧ v f ≠ v g := by
  classical
  by_cases hn : ∃ f g, G.Adj f g ∧ v f ≠ v g
  · exact Or.inr hn
  · left
    obtain ⟨a,ha⟩ := (SimpleGraph.connected_iff_exists_forall_reachable G).mp hg
    refine ⟨v a, fun f => ?_⟩
    obtain ⟨p⟩ := ha f
    symm
    apply walk_eq_of_adj_eq v ?_ p
    intro f g he
    by_contra hne
    exact hn ⟨f,g,he,hne⟩

lemma side_weight_le {m : ℕ} (h : CheckGrid m → F2) (s : Fin 4) :
    weight (fun k => trace4 h (s,k)) ≤ weight (trace4 h) := by
  rw [weight_prod]
  exact Finset.single_le_sum (f := fun a => weight (fun k => trace4 h (a,k)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- Different face shifts force every seam parameter into at least one of the
two actual shifted side supports. The complete trace counts those supports. -/
lemma seam_length_le {m : ℕ} (h q : CheckGrid m → F2)
    (s t : Fin 4) (he : ∀ k, trace4 h (s,k) = trace4 q (t,k))
    (b c : F2) (hbc : b ≠ c) :
    m+1 ≤ weight (trace4 (fun p => h p+b)) +
      weight (trace4 (fun p => q p+c)) := by
  classical
  have shifted (r : CheckGrid m → F2) (d : F2) (u : Fin 4) (k : Fin (m+1)) :
      trace4 (fun p => r p+d) (u,k) = trace4 r (u,k) + d := by
    fin_cases u <;> rfl
  have cover (k : Fin (m+1)) :
      trace4 (fun p => h p+b) (s,k) ≠ 0 ∨
      trace4 (fun p => q p+c) (t,k) ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [shifted, he k] at hn
    rw [shifted] at hn
    exact hbc (add_left_cancel (hn.1.trans hn.2.symm))
  have count : m+1 ≤ weight (fun k => trace4 (fun p => h p+b) (s,k)) +
      weight (fun k => trace4 (fun p => q p+c) (t,k)) := by
    simp only [weight, support, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    calc
      m+1 = ∑ _k : Fin (m+1), 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        rcases cover k with hk | hk <;> simp [hk]
  exact count.trans (Nat.add_le_add (side_weight_le _ s) (side_weight_le _ t))

lemma pair_energy_le {A : Type*} [Fintype A] (E : A → ℕ) (f g : A) (hne : f ≠ g) :
    E f + E g ≤ ∑ a, E a := by
  classical
  calc
    E f + E g = ∑ a ∈ ({f,g} : Finset A), E a := by simp [hne]
    _ ≤ ∑ a, E a := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Connected gluing for actual rectangular check functions. The structural
hypothesis equates complete parameterized sides of each actual graph edge.
The same single scalar bounds both the volume and the full four-side trace. -/
theorem connected_shift_bounds {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hg : G.Connected) (m : ℕ) (h : A → CheckGrid m → F2)
    (seams : ∀ f g, G.Adj f g → ∃ s t : Fin 4,
      ∀ k : Fin (m+1), trace4 (h f) (s,k) = trace4 (h g) (t,k)) :
    ∃ b : F2,
      (∑ f, weight (fun p => h f p+b)) ≤
        4*(Fintype.card A+1)*(m+1)*(∑ f, weight (gradient (h f))) ∧
      (∑ f, weight (trace4 (fun p => h f p+b))) ≤
        16*(Fintype.card A+1)*(∑ f, weight (gradient (h f))) := by
  classical
  choose shifts bounds using (fun f => exists_shift_bounds m (h f))
  let E : ℕ := ∑ f, weight (gradient (h f))
  rcases constant_or_adj_ne G hg shifts with hc | ⟨f,g,hfg,hne⟩
  · obtain ⟨b,hb⟩ := hc
    refine ⟨b, ?_, ?_⟩
    · calc
        (∑ f, weight (fun p => h f p+b)) ≤ ∑ f, (m+1)*weight (gradient (h f)) := by
          apply Finset.sum_le_sum
          intro f _
          simpa only [hb f] using (bounds f).1
        _ = (m+1)*E := by rw [Finset.mul_sum]
        _ ≤ 4*(Fintype.card A+1)*(m+1)*E := by
          have hc : 1 ≤ 4*(Fintype.card A+1) := by omega
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right ((m+1)*E) hc
    · calc
        (∑ f, weight (trace4 (fun p => h f p+b))) ≤
            ∑ f, 4*weight (gradient (h f)) := by
          apply Finset.sum_le_sum
          intro f _
          simpa only [hb f] using (bounds f).2
        _ = 4*E := by rw [Finset.mul_sum]
        _ ≤ 16*(Fintype.card A+1)*E := by
          have hc : 4 ≤ 16*(Fintype.card A+1) := by omega
          exact Nat.mul_le_mul_right E hc
  · obtain ⟨s,t,hst⟩ := seams f g hfg
    have hlen : m+1 ≤ 4*E := by
      calc
        m+1 ≤ weight (trace4 (fun p => h f p+shifts f)) +
            weight (trace4 (fun p => h g p+shifts g)) :=
          seam_length_le (h f) (h g) s t hst _ _ hne
        _ ≤ 4*weight (gradient (h f)) + 4*weight (gradient (h g)) :=
          Nat.add_le_add (bounds f).2 (bounds g).2
        _ = 4*(weight (gradient (h f)) + weight (gradient (h g))) := by omega
        _ ≤ 4*E := Nat.mul_le_mul_left 4
          (pair_energy_le (fun a => weight (gradient (h a))) f g hfg.ne)
    refine ⟨0, ?_, ?_⟩
    · calc
        (∑ f, weight (fun p => h f p+0)) ≤
            ∑ _f : A, (m+1)*(m+1) := by
          apply Finset.sum_le_sum
          intro f _
          simpa [CheckGrid] using weight_le_card (fun p => h f p+0)
        _ = Fintype.card A*(m+1)*(m+1) := by simp [Nat.mul_assoc]
        _ ≤ 4*(Fintype.card A+1)*(m+1)*E := by
          have hm := Nat.mul_le_mul_left (Fintype.card A*(m+1)) hlen
          nlinarith
    · calc
        (∑ f, weight (trace4 (fun p => h f p+0))) ≤
            ∑ _f : A, 4*(m+1) := by
          apply Finset.sum_le_sum
          intro f _
          simpa using weight_le_card (trace4 (fun p => h f p+0))
        _ = Fintype.card A*(4*(m+1)) := by simp
        _ ≤ 16*(Fintype.card A+1)*E := by
          have hm := Nat.mul_le_mul_left (4*Fintype.card A) hlen
          nlinarith

/-- The empty index type is permitted with preconnectedness. For a nonempty
index type this is the connected theorem above, with exactly the same bounds. -/
theorem preconnected_shift_bounds {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hg : G.Preconnected) (m : ℕ) (h : A → CheckGrid m → F2)
    (seams : ∀ f g, G.Adj f g → ∃ s t : Fin 4,
      ∀ k : Fin (m+1), trace4 (h f) (s,k) = trace4 (h g) (t,k)) :
    ∃ b : F2,
      (∑ f, weight (fun p => h f p+b)) ≤
        4*(Fintype.card A+1)*(m+1)*(∑ f, weight (gradient (h f))) ∧
      (∑ f, weight (trace4 (fun p => h f p+b))) ≤
        16*(Fintype.card A+1)*(∑ f, weight (gradient (h f))) := by
  cases isEmpty_or_nonempty A with
  | inl hA =>
    letI := hA
    exact ⟨0, by simp, by simp⟩
  | inr hA =>
    letI := hA
    exact connected_shift_bounds G ⟨hg⟩ m h seams

end FractionalDimension.ConeTrace
