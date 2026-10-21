import SquareGridCleaningBounds

namespace FractionalDimension.RectangleTrace
open SquareGridCleaning
open scoped BigOperators Classical

abbrev CheckGrid (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev Edge (m : ℕ) := (Fin m × Fin (m+1)) ⊕ (Fin (m+1) × Fin m)

def horizontal {m : ℕ} (h : CheckGrid m → F2) (e : Fin m × Fin (m+1)) : F2 :=
  h (e.1.castSucc,e.2) + h (e.1.succ,e.2)
def vertical {m : ℕ} (h : CheckGrid m → F2) (e : Fin (m+1) × Fin m) : F2 :=
  h (e.1,e.2.castSucc) + h (e.1,e.2.succ)
def gradient {m : ℕ} (h : CheckGrid m → F2) : Edge m → F2 :=
  Sum.elim (horizontal h) (vertical h)
def trace {m : ℕ} (h : CheckGrid m → F2) : Fin (m+1) ⊕ Fin (m+1) → F2 :=
  Sum.elim (fun j => h (Fin.last m,j)) (fun i => h (i,Fin.last m))

lemma weight_sum {A B : Type*} [Fintype A] [Fintype B] (f : A → F2) (g : B → F2) :
    weight (Sum.elim f g) = weight f + weight g := by
  classical
  simp only [weight, support, Finset.card_filter]
  exact Fintype.sum_sum_type _

lemma weight_le_card {A : Type*} [Fintype A] (f : A → F2) :
    weight f ≤ Fintype.card A := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

lemma line_constant {m : ℕ} (f : Fin (m+1) → F2)
    (hf : ∀ i : Fin m, f i.castSucc + f i.succ = 0) (i j : Fin (m+1)) :
    f i = f j := by
  have hz : ∀ k : Fin (m+1), f k = f 0 := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have he := hf k
      have hh : f k.succ = f k.castSucc := by
        calc
          f k.succ = f k.castSucc + (f k.castSucc + f k.succ) := by
            rw [← add_assoc, twice, zero_add]
          _ = f k.castSucc := by rw [he, add_zero]
      exact hh.trans ih
  exact (hz i).trans (hz j).symm

noncomputable def badRows {m : ℕ} (h : CheckGrid m → F2) : Finset (Fin (m+1)) :=
  (support (horizontal h)).image Prod.snd
noncomputable def badCols {m : ℕ} (h : CheckGrid m → F2) : Finset (Fin (m+1)) :=
  (support (vertical h)).image Prod.fst

lemma badRows_card {m : ℕ} (h : CheckGrid m → F2) :
    (badRows h).card ≤ weight (horizontal h) := Finset.card_image_le
lemma badCols_card {m : ℕ} (h : CheckGrid m → F2) :
    (badCols h).card ≤ weight (vertical h) := Finset.card_image_le

lemma good_row_constant {m : ℕ} (h : CheckGrid m → F2) (j : Fin (m+1))
    (hj : j ∉ badRows h) (i k : Fin (m+1)) : h (i,j) = h (k,j) := by
  apply line_constant (fun t => h (t,j)) ?_ i k
  intro t
  by_contra hn
  apply hj
  refine Finset.mem_image.mpr ⟨(t,j), ?_, rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hn⟩

lemma good_col_constant {m : ℕ} (h : CheckGrid m → F2) (i : Fin (m+1))
    (hi : i ∉ badCols h) (j k : Fin (m+1)) : h (i,j) = h (i,k) := by
  apply line_constant (fun t => h (i,t)) ?_ j k
  intro t
  by_contra hn
  apply hi
  refine Finset.mem_image.mpr ⟨(i,t), ?_, rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hn⟩

lemma exists_good {m : ℕ} (s : Finset (Fin (m+1))) (hs : s.card < m+1) :
    ∃ i, i ∉ s := by
  classical
  by_contra hn
  push_neg at hn
  have he : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hn
  simp [he] at hs

/-- The high-gradient case needs only the actual total cardinalities. -/
lemma large_gradient {m : ℕ} (h : CheckGrid m → F2)
    (he : m+1 ≤ weight (gradient h)) :
    weight (fun p => h p + 0) ≤ (m+1) * weight (gradient h) ∧
    weight (trace (fun p => h p + 0)) ≤ 2 * weight (gradient h) := by
  constructor
  · exact (weight_le_card _).trans (by simpa [CheckGrid] using Nat.mul_le_mul_left (m+1) he)
  · exact (weight_le_card _).trans (by simpa [Nat.two_mul] using Nat.mul_le_mul_left 2 he)

lemma weight_le_of_support_subset {A : Type*} [Fintype A] (f : A → F2)
    (s : Finset A) (hs : ∀ a, f a ≠ 0 → a ∈ s) : weight f ≤ s.card := by
  classical
  apply Finset.card_le_card
  intro a ha
  exact hs a ((Finset.mem_filter.mp ha).2)

/-- Good perpendicular lines fix a common value; each nonzero remainder needs
both a varying row and a varying column. No expansion estimate is assumed. -/
lemma good_cross_bounds {m : ℕ} (h : CheckGrid m → F2)
    (a c : Fin (m+1)) (ha : a ∉ badCols h) (hc : c ∉ badRows h) :
    weight (fun p => h p + h (a,c)) ≤ (m+1) * weight (gradient h) ∧
    weight (trace (fun p => h p + h (a,c))) ≤ weight (gradient h) := by
  classical
  let f : CheckGrid m → F2 := fun p => h p + h (a,c)
  have row_mem (i j : Fin (m+1)) (hn : f (i,j) ≠ 0) : j ∈ badRows h := by
    by_contra hj
    apply hn
    have he : h (i,j) = h (a,c) :=
      (good_row_constant h j hj i a).trans (good_col_constant h a ha j c)
    change h (i,j) + h (a,c) = 0
    rw [he, twice]
  have col_mem (i j : Fin (m+1)) (hn : f (i,j) ≠ 0) : i ∈ badCols h := by
    by_contra hi
    apply hn
    have he : h (i,j) = h (a,c) :=
      (good_col_constant h i hi j c).trans (good_row_constant h c hc i a)
    change h (i,j) + h (a,c) = 0
    rw [he, twice]
  have eg : weight (gradient h) = weight (horizontal h) + weight (vertical h) :=
    weight_sum _ _
  constructor
  · calc
      weight f ≤ (Finset.univ ×ˢ badRows h).card := by
        apply weight_le_of_support_subset
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, row_mem p.1 p.2 hp⟩
      _ = (m+1) * (badRows h).card := by simp
      _ ≤ (m+1) * weight (horizontal h) := Nat.mul_le_mul_left _ (badRows_card h)
      _ ≤ (m+1) * weight (gradient h) := by rw [eg]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · calc
      weight (trace f) = weight (fun j => f (Fin.last m,j)) +
          weight (fun i => f (i,Fin.last m)) := weight_sum _ _
      _ ≤ (badRows h).card + (badCols h).card :=
        Nat.add_le_add
          (weight_le_of_support_subset _ _ (fun j hj => row_mem _ _ hj))
          (weight_le_of_support_subset _ _ (fun i hi => col_mem _ _ hi))
      _ ≤ weight (horizontal h) + weight (vertical h) :=
        Nat.add_le_add (badRows_card h) (badCols_card h)
      _ = weight (gradient h) := eg.symm

/-- Actual rectangular functional bounds, including the singleton grid m=0.
The same chosen scalar works for volume and the two separately counted sides. -/
theorem exists_shift_bounds (m : ℕ) (h : CheckGrid m → F2) :
    ∃ b : F2,
      weight (fun p => h p + b) ≤ (m+1) * weight (gradient h) ∧
      weight (trace (fun p => h p + b)) ≤ 2 * weight (gradient h) := by
  by_cases he : m+1 ≤ weight (gradient h)
  · exact ⟨0, large_gradient h he⟩
  · have eg : weight (gradient h) = weight (horizontal h) + weight (vertical h) :=
      weight_sum _ _
    have hr := badRows_card h
    have hv := badCols_card h
    obtain ⟨c,hc⟩ := exists_good (badRows h) (by omega)
    obtain ⟨a,ha⟩ := exists_good (badCols h) (by omega)
    obtain ⟨hp,ht⟩ := good_cross_bounds h a c ha hc
    exact ⟨h (a,c), hp, ht.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

/-- Requested constants, weakened from the proved constants 1 and 2. -/
theorem requested_bounds (m : ℕ) (h : CheckGrid m → F2) :
    ∃ b : F2,
      weight (fun p => h p + b) ≤ 2*(m+1)*weight (gradient h) ∧
      weight (trace (fun p => h p + b)) ≤ 8*weight (gradient h) := by
  obtain ⟨b,hp,ht⟩ := exists_shift_bounds m h
  refine ⟨b, hp.trans ?_, ht.trans ?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)

/-- A constant shift leaves the actual internal gradient unchanged. -/
theorem gradient_shift {m : ℕ} (h : CheckGrid m → F2) (b : F2) :
    gradient (fun p => h p + b) = gradient h := by
  funext e
  cases e with
  | inl e =>
    dsimp [gradient, horizontal]
    rw [add_add_add_comm, twice, add_zero]
  | inr e =>
    dsimp [gradient, vertical]
    rw [add_add_add_comm, twice, add_zero]

/-- Explicit singleton correction: no internal links and both trace entries zero. -/
theorem singleton_corrected (h : CheckGrid 0 → F2) (p : CheckGrid 0) :
    h p + h (0,0) = 0 := by
  have hp : p = (0,0) := by
    apply Prod.ext <;> apply Fin.ext
    · have := p.1.isLt; change p.1.val = 0; omega
    · have := p.2.isLt; change p.2.val = 0; omega
  rw [hp, twice]

theorem singleton_no_edge (e : Edge 0) : False := by
  cases e with
  | inl e => exact Fin.elim0 e.1
  | inr e => exact Fin.elim0 e.2

end FractionalDimension.RectangleTrace
