import Auxiliary.LocalRellich20261016.RectangleEstimate

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

def meshPoint (a b : ℝ) (n i : ℕ) : ℝ := a + (b-a)*(i:ℝ)/(n+1:ℕ)

@[simp] theorem meshPoint_zero (a b : ℝ) (n : ℕ) : meshPoint a b n 0 = a := by
  simp [meshPoint]

@[simp] theorem meshPoint_last (a b : ℝ) (n : ℕ) : meshPoint a b n (n+1) = b := by
  unfold meshPoint
  rw [mul_div_cancel_right₀ _ (by positivity)]
  ring

theorem meshPoint_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : Monotone (meshPoint a b n) := by
  intro i j hij
  change a + (b-a)*(i:ℝ)/(n+1:ℕ) ≤ a + (b-a)*(j:ℝ)/(n+1:ℕ)
  have hden : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by positivity
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) hden) a

theorem meshPoint_step (a b : ℝ) (n i : ℕ) :
    meshPoint a b n (i+1) - meshPoint a b n i = (b-a)/(n+1:ℕ) := by
  simp only [meshPoint, Nat.cast_add, Nat.cast_one]
  ring

theorem meshPoint_strict {a b : ℝ} (hab : a < b) (n i : ℕ) :
    meshPoint a b n i < meshPoint a b n (i+1) := by
  apply sub_pos.mp
  rw [meshPoint_step]
  exact div_pos (sub_pos.mpr hab) (by positivity)

/-- Existence of a cell is proved from consecutive endpoints, not assumed. -/
theorem exists_interval_index (v : ℕ → ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (v 0) (v N)) : ∃ i, i < N ∧ x ∈ Ioc (v i) (v (i+1)) := by
  induction N with
  | zero => exact (not_lt_of_ge hx.2 hx.1).elim
  | succ N ih =>
    by_cases h : x ≤ v N
    · obtain ⟨i,hi,hxi⟩ := ih ⟨hx.1,h⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
    · exact ⟨N, Nat.lt_succ_self N, lt_of_not_ge h, hx.2⟩

abbrev GridIndex (n : ℕ) := Fin (n+1) × Fin (n+1)

def gridCell (a b : Plane) (n : ℕ) (i : GridIndex n) : Set Plane :=
  Ioc (meshPoint a.1 b.1 n i.1.val) (meshPoint a.1 b.1 n (i.1.val+1)) ×ˢ
  Ioc (meshPoint a.2 b.2 n i.2.val) (meshPoint a.2 b.2 n (i.2.val+1))

theorem gridCell_measurable (a b : Plane) (n : ℕ) (i : GridIndex n) :
    MeasurableSet (gridCell a b n i) := measurableSet_Ioc.prod measurableSet_Ioc

theorem gridCell_subset {a b : Plane} (hab : a ≤ b) (n : ℕ) (i : GridIndex n) :
    gridCell a b n i ⊆ Ioc a.1 b.1 ×ˢ Ioc a.2 b.2 := by
  intro p hp
  constructor
  · constructor
    · have h := meshPoint_mono hab.1 n (Nat.zero_le i.1.val)
      simpa only [meshPoint_zero] using h.trans_lt hp.1.1
    · have h := meshPoint_mono hab.1 n (Nat.succ_le_of_lt i.1.isLt)
      simpa only [meshPoint_last] using hp.1.2.trans h
  · constructor
    · have h := meshPoint_mono hab.2 n (Nat.zero_le i.2.val)
      simpa only [meshPoint_zero] using h.trans_lt hp.2.1
    · have h := meshPoint_mono hab.2 n (Nat.succ_le_of_lt i.2.isLt)
      simpa only [meshPoint_last] using hp.2.2.trans h

theorem gridCell_union {a b : Plane} (hab : a ≤ b) (n : ℕ) :
    (⋃ i : GridIndex n, gridCell a b n i) = Ioc a.1 b.1 ×ˢ Ioc a.2 b.2 := by
  apply Subset.antisymm
  · exact iUnion_subset fun i => gridCell_subset hab n i
  · intro p hp
    obtain ⟨i,hi,hpi⟩ := exists_interval_index (meshPoint a.1 b.1 n) (n+1) (by simpa using hp.1)
    obtain ⟨j,hj,hpj⟩ := exists_interval_index (meshPoint a.2 b.2 n) (n+1) (by simpa using hp.2)
    exact mem_iUnion.mpr ⟨(⟨i,hi⟩,⟨j,hj⟩), hpi, hpj⟩

theorem meshIntervals_disjoint {a b : ℝ} (hab : a ≤ b) (n : ℕ) {i j : Fin (n+1)}
    (hij : i ≠ j) : Disjoint
    (Ioc (meshPoint a b n i.val) (meshPoint a b n (i.val+1)))
    (Ioc (meshPoint a b n j.val) (meshPoint a b n (j.val+1))) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le (meshPoint_mono hab n (Nat.succ_le_of_lt h))
  · exact (Ioc_disjoint_Ioc_of_le (meshPoint_mono hab n (Nat.succ_le_of_lt h))).symm

theorem gridCell_disjoint {a b : Plane} (hab : a ≤ b) (n : ℕ) :
    Pairwise (fun i j : GridIndex n => Disjoint (gridCell a b n i) (gridCell a b n j)) := by
  intro i j hij
  by_cases hx : i.1 = j.1
  · have hy : i.2 ≠ j.2 := by intro h; exact hij (Prod.ext hx h)
    exact Set.disjoint_left.mpr (fun p hi hj =>
      (Set.disjoint_left.mp (meshIntervals_disjoint hab.2 n hy)) hi.2 hj.2)
  · exact Set.disjoint_left.mpr (fun p hi hj =>
      (Set.disjoint_left.mp (meshIntervals_disjoint hab.1 n hx)) hi.1 hj.1)

/-- The concrete finite grid, as actual measurable finite-measure cells. -/
def uniformCells (a b : Plane) (n : ℕ) : Cells a b (GridIndex n) where
  cell := gridCell a b n
  measurable := gridCell_measurable a b n
  finite := fun i => measure_ne_top _ _

theorem rectangleMeasure_Ioc (a b : Plane) :
    rectangleMeasure a b = (volume.prod volume).restrict (Ioc a.1 b.1 ×ˢ Ioc a.2 b.2) := by
  unfold rectangleMeasure
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioc_eq_restrict_Icc, restrict_Ioc_eq_restrict_Icc]

end Auxiliary.LocalRellich20261016
