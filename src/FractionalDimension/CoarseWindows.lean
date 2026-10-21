import FractionalDimension.ExactStabilization

namespace FractionalDimension.CarrierGeometry

attribute [local instance] Classical.propDecidable

/-- The concrete coarse grid walls in one radius-r coordinate window. -/
def coarseWallWindow (js : List ℕ) (s k r : ℕ) : Finset ℕ :=
  (Finset.Icc (s-r) (s+r+1)).filter (fun t => suffixScale js k ∣ t)

theorem coarse_gate_grid {js : List ℕ} {i : Fin js.length} {k t : ℕ}
    (hi : i.val < k) (ht : GateAt js i t) : suffixScale js k ∣ t :=
  dvd_trans (suffixScale_dvd (by omega : i.val+1 ≤ k)) ht.1

theorem AxisPlan.span_le_length {L s x : ℕ} (A : AxisPlan L s x) :
    A.b-A.a ≤ A.length := by
  classical
  have hs := A.start_bounds
  have hx := A.finish_bounds
  unfold AxisPlan.length axisLength coordinateGap
  split_ifs <;> omega

theorem AxisPlan.walls_in_window {L s x r : ℕ} (A : AxisPlan L s x)
    (hr : A.length ≤ r) (t : ℕ) (ht : t ∈ A.walls) : s-r ≤ t ∧ t ≤ s+r+1 := by
  have := A.wall_bounds t ht
  have := A.span_le_length
  have := A.start_bounds
  omega

/-- Forget assigned walls without changing the actual endpoints or extrema. -/
def AxisPlan.restrict {L s x : ℕ} (A : AxisPlan L s x) (walls : Finset ℕ)
    (hw : walls ⊆ A.walls) : AxisPlan L s x where
  a := A.a
  b := A.b
  walls := walls
  start_bounds := A.start_bounds
  finish_bounds := A.finish_bounds
  upper_lt := A.upper_lt
  wall_bounds := fun t ht => A.wall_bounds t (hw ht)

theorem AxisPlan.restrict_length_le {L s x : ℕ} (A : AxisPlan L s x) (walls : Finset ℕ)
    (hw : walls ⊆ A.walls) : (A.restrict walls hw).length ≤ A.length := by
  classical
  have hlo : (if A.a ∈ walls then 1 else 0 : ℕ) ≤ (if A.a ∈ A.walls then 1 else 0) := by
    split_ifs with h h' h' <;> first | omega | exact False.elim (h' (hw h))
  have hhi : (if A.b+1 ∈ walls then 1 else 0 : ℕ) ≤ (if A.b+1 ∈ A.walls then 1 else 0) := by
    split_ifs with h h' h' <;> first | omega | exact False.elim (h' (hw h))
  unfold AxisPlan.length axisLength
  dsimp [AxisPlan.restrict]
  exact Nat.add_le_add
    (Nat.add_le_add_left hlo (2 * (A.b - A.a) - coordinateGap x s)) hhi

noncomputable def AxisPlan.coarseOnly {L s x : ℕ} (A : AxisPlan L s x) (js : List ℕ) (k : ℕ) :
    AxisPlan L s x :=
  A.restrict (A.walls.filter (fun t => ∃ i : Fin js.length, i.val < k ∧ GateAt js i t))
    (Finset.filter_subset _ _)

theorem AxisPlan.coarseOnly_length_le {L s x : ℕ} (A : AxisPlan L s x) (js : List ℕ) (k : ℕ) :
    (A.coarseOnly js k).length ≤ A.length := A.restrict_length_le _ _

theorem AxisPlan.coarseOnly_window {L s x r : ℕ} (A : AxisPlan L s x)
    (js : List ℕ) (k : ℕ) (hr : A.length ≤ r) :
    (A.coarseOnly js k).walls ⊆ coarseWallWindow js s k r := by
  intro t ht
  obtain ⟨ht, i, hi, hg⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (A.walls_in_window hr t ht), coarse_gate_grid hi hg⟩

/-- Retain only walls of required coarse orders. -/
noncomputable def PairPlan.coarseOnly {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : PairPlan encode c d k where
  X := P.X.coarseOnly js k
  Y := P.Y.coarseOnly js k
  covers := by
    intro i hi hdiff
    rcases P.covers i hi hdiff with ⟨t, ht, hg⟩ | ⟨t, ht, hg⟩
    · exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨ht, i, hi, hg⟩, hg⟩
    · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨ht, i, hi, hg⟩, hg⟩

theorem PairPlan.coarseOnly_length_le {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : P.coarseOnly.length ≤ P.length :=
  max_le_max (P.X.coarseOnly_length_le js k) (P.Y.coarseOnly_length_le js k)

end FractionalDimension.CarrierGeometry
