import FractionalDimension.SupportMinimal
import Mathlib.Data.Finset.Sort

/-! Consecutive pairing of sorted finite even sets, and binary orthogonal overlaps. -/
namespace FractionalDimension.EvenPairing

/-- Toggle the last binary digit of an index. -/
def next (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem next_lt {m i : ℕ} (hm : Even m) (hi : i < m) : next i < m := by
  obtain ⟨k, hk⟩ := hm
  unfold next
  split <;> omega

theorem next_next (i : ℕ) : next (next i) = i := by
  unfold next
  split <;> split <;> omega

theorem next_ne (i : ℕ) : next i ≠ i := by
  unfold next
  split <;> omega

theorem next_pairId (i : ℕ) : next i / 2 = i / 2 := by
  unfold next
  split <;> omega

variable {α : Type*} [LinearOrder α]

/-- Position in the increasing enumeration (the sorted finite list). -/
noncomputable def rank (s : Finset α) (x : s) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm x

/-- The mate at the adjacent position in the sorted enumeration. -/
noncomputable def mate (s : Finset α) (h : Even s.card) (x : s) : s :=
  s.orderIsoOfFin rfl ⟨next (rank s x).val, next_lt h (rank s x).isLt⟩

@[simp] theorem rank_mate (s : Finset α) (h : Even s.card) (x : s) :
    (rank s (mate s h x)).val = next (rank s x).val := by
  simp [rank, mate]

theorem mate_mem (s : Finset α) (h : Even s.card) (x : s) :
    (mate s h x).val ∈ s := (mate s h x).property

theorem rank_injective (s : Finset α) : Function.Injective (rank s) :=
  (s.orderIsoOfFin rfl).symm.injective

theorem mate_involutive (s : Finset α) (h : Even s.card) :
    Function.Involutive (mate s h) := by
  intro x
  apply rank_injective s
  apply Fin.ext
  simp only [rank_mate, next_next]

theorem mate_ne (s : Finset α) (h : Even s.card) (x : s) : mate s h x ≠ x := by
  intro he
  have := congrArg (fun y => (rank s y).val) he
  change (rank s (mate s h x)).val = (rank s x).val at this
  rw [rank_mate] at this
  exact next_ne _ this

/-- Each unordered pair has the ID of its consecutive block. -/
noncomputable def pairId (s : Finset α) (x : s) : ℕ := (rank s x).val / 2

theorem pairId_mate (s : Finset α) (h : Even s.card) (x : s) :
    pairId s (mate s h x) = pairId s x := by
  simp [pairId, next_pairId]

/-- An ID identifies exactly one pair: different pairs have distinct IDs. -/
theorem pairId_eq_iff (s : Finset α) (h : Even s.card) (x y : s) :
    pairId s x = pairId s y ↔ y = x ∨ y = mate s h x := by
  constructor
  · intro hid
    have hx := (rank s x).isLt
    have hy := (rank s y).isLt
    have hi : (rank s y).val = (rank s x).val ∨
        (rank s y).val = next (rank s x).val := by
      unfold pairId at hid
      unfold next
      split <;> omega
    rcases hi with hi | hi
    · exact Or.inl (rank_injective s (Fin.ext hi))
    · right
      apply rank_injective s
      apply Fin.ext
      simpa only [rank_mate] using hi
  · rintro (rfl | rfl)
    · rfl
    · exact (pairId_mate s h x).symm

/-- Every occurrence has exactly one partner, and is itself partnered exactly once. -/
theorem paired_once (s : Finset α) (h : Even s.card) (x : s) :
    ∃! y : s, mate s h y = x := by
  refine ⟨mate s h x, mate_involutive s h x, ?_⟩
  intro y hy
  have := congrArg (mate s h) hy
  simpa only [mate_involutive s h y] using this

/-- The left endpoint of block `k` in the sorted list. -/
noncomputable def left (s : Finset α) (_h : Even s.card) (k : Fin (s.card / 2)) : s :=
  s.orderIsoOfFin rfl ⟨2 * k.val, by omega⟩

/-- The right endpoint of block `k` in the sorted list. -/
noncomputable def right (s : Finset α) (_h : Even s.card) (k : Fin (s.card / 2)) : s :=
  s.orderIsoOfFin rfl ⟨2 * k.val + 1, by omega⟩

theorem mate_left (s : Finset α) (h : Even s.card) (k : Fin (s.card / 2)) :
    mate s h (left s h k) = right s h k := by
  apply rank_injective s
  apply Fin.ext
  rw [rank_mate]
  simp [left, right, rank, next]

theorem left_lt_right (s : Finset α) (h : Even s.card) (k : Fin (s.card / 2)) :
    (left s h k).val < (right s h k).val := by
  exact (s.orderEmbOfFin rfl).strictMono (by change 2 * k.val < 2 * k.val + 1; omega)

theorem pairId_left (s : Finset α) (h : Even s.card) (k : Fin (s.card / 2)) :
    pairId s (left s h k) = k.val := by
  simp [pairId, left, rank]

theorem blocks_distinct (s : Finset α) (h : Even s.card)
    (j k : Fin (s.card / 2)) (hne : j ≠ k) :
    pairId s (left s h j) ≠ pairId s (left s h k) := by
  simpa only [pairId_left, ne_eq, Fin.val_inj] using hne

/-- Every sorted occurrence belongs to exactly one consecutive block. -/
theorem exists_unique_block (s : Finset α) (h : Even s.card) (x : s) :
    ∃! k : Fin (s.card / 2), x = left s h k ∨ x = right s h k := by
  have hx := (rank s x).isLt
  have heven := h
  obtain ⟨m, hm⟩ := heven
  have hk : (rank s x).val / 2 < s.card / 2 := by omega
  let k : Fin (s.card / 2) := ⟨(rank s x).val / 2, hk⟩
  have hid : pairId s x = pairId s (left s h k) := by
    rw [pairId_left]; rfl
  have hex := (pairId_eq_iff s h (left s h k) x).mp hid.symm
  rw [mate_left] at hex
  refine ⟨k, hex, ?_⟩
  intro j hj
  apply Fin.ext
  have hjid : pairId s x = j.val := by
    rcases hj with rfl | rfl
    · exact pairId_left s h j
    · rw [← mate_left, pairId_mate, pairId_left]
  exact hjid.symm

variable {ι : Type*} [Fintype ι]

/-- Actual binary overlap, rather than an assumed even set. -/
def overlap (u v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => u i ≠ 0 ∧ v i ≠ 0)

@[simp] theorem mem_overlap (u v : ι → ZMod 2) (i : ι) :
    i ∈ overlap u v ↔ u i ≠ 0 ∧ v i ≠ 0 := by simp [overlap]

theorem binary_mul (a b : ZMod 2) :
    a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- The binary dot product counts the overlap modulo two. -/
theorem dot_eq_card_overlap (u v : ι → ZMod 2) :
    (∑ i, u i * v i) = ((overlap u v).card : ZMod 2) := by
  classical
  simp only [binary_mul]
  simp [overlap, Finset.sum_boole]

/-- Orthogonality implies even overlap; evenness is a conclusion. -/
theorem even_overlap_of_orthogonal (u v : ι → ZMod 2)
    (h : ∑ i, u i * v i = 0) : Even (overlap u v).card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← dot_eq_card_overlap, h]

/-- The concrete sorted matching for any orthogonal pair of binary words. -/
noncomputable def overlapMate [LinearOrder ι] (u v : ι → ZMod 2)
    (h : ∑ i, u i * v i = 0) : overlap u v → overlap u v :=
  mate (overlap u v) (even_overlap_of_orthogonal u v h)

theorem overlapMate_spec [LinearOrder ι] (u v : ι → ZMod 2)
    (h : ∑ i, u i * v i = 0) :
    Function.Involutive (overlapMate u v h) ∧
    (∀ x, overlapMate u v h x ≠ x) ∧
    (∀ x, (overlapMate u v h x).val ∈ overlap u v) :=
  ⟨mate_involutive _ _, mate_ne _ _, mate_mem _ _⟩

end FractionalDimension.EvenPairing
