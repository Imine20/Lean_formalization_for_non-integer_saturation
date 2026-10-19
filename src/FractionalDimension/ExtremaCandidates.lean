import FractionalDimension.ExactStabilization

namespace FractionalDimension.CarrierGeometry

/-- Fixed lower anchor determined by the root and assigned walls. -/
noncomputable def lowerAnchor (s : ℕ) (walls : Finset ℕ) : ℕ :=
  (insert s walls).min' (Finset.insert_nonempty s walls)

/-- Fixed upper anchor determined by the root and cells just below assigned walls. -/
noncomputable def upperAnchor (s : ℕ) (walls : Finset ℕ) : ℕ :=
  (insert s (walls.image (fun t => t-1))).max'
    (Finset.insert_nonempty s _)

theorem lowerAnchor_le_start (s : ℕ) (walls : Finset ℕ) : lowerAnchor s walls ≤ s :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem lowerAnchor_le_wall (s t : ℕ) (walls : Finset ℕ) (ht : t ∈ walls) :
    lowerAnchor s walls ≤ t :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem ht)

theorem start_le_upperAnchor (s : ℕ) (walls : Finset ℕ) : s ≤ upperAnchor s walls :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem wall_le_upperAnchor (s t : ℕ) (walls : Finset ℕ) (ht : t ∈ walls) :
    t ≤ upperAnchor s walls + 1 := by
  have hh : t-1 ≤ upperAnchor s walls :=
    Finset.le_max' (insert s (walls.image (fun t => t-1))) (t-1)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun t => t-1) ht))
  omega

theorem axisLength_contract (a b a' b' s x hm hp hm' hp' : ℕ)
    (ha : a ≤ a') (hb : b' ≤ b)
    (hs : a' ≤ s ∧ s ≤ b') (hx : a' ≤ x ∧ x ≤ b')
    (hm1 : hm ≤ 1) (hp1 : hp ≤ 1) (hm1' : hm' ≤ 1) (hp1' : hp' ≤ 1)
    (hmeq : a' = a → hm' = hm) (hpeq : b' = b → hp' = hp) :
    axisLength a' b' s x hm' hp' ≤ axisLength a b s x hm hp := by
  by_cases heqa : a' = a <;> by_cases heqb : b' = b
  all_goals
    have hma := hmeq
    have hpa := hpeq
    unfold axisLength coordinateGap
    omega

/-- Canonical inward contraction. Only endpoints, assigned walls, and cells
immediately below assigned walls can be selected as extremes. -/
noncomputable def AxisPlan.contract {L s x : ℕ} (A : AxisPlan L s x) : AxisPlan L s x where
  a := min (lowerAnchor s A.walls) x
  b := max (upperAnchor s A.walls) x
  walls := A.walls
  start_bounds := by
    have := lowerAnchor_le_start s A.walls
    have := start_le_upperAnchor s A.walls
    omega
  finish_bounds := by omega
  upper_lt := by
    have hu : upperAnchor s A.walls ≤ A.b := by
      apply Finset.max'_le
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact A.start_bounds.2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        have := A.wall_bounds t ht; omega
    have := A.finish_bounds.2
    have := A.upper_lt
    omega
  wall_bounds := by
    intro t ht
    have := lowerAnchor_le_wall s t A.walls ht
    have := wall_le_upperAnchor s t A.walls ht
    omega

theorem AxisPlan.contract_inside {L s x : ℕ} (A : AxisPlan L s x) :
    A.a ≤ A.contract.a ∧ A.contract.b ≤ A.b := by
  have hl : A.a ≤ lowerAnchor s A.walls := by
    apply Finset.le_min'
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact A.start_bounds.1
    · exact (A.wall_bounds t ht).1
  have hu : upperAnchor s A.walls ≤ A.b := by
    apply Finset.max'_le
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact A.start_bounds.2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have := A.wall_bounds t ht; omega
  have := A.finish_bounds
  simp only [AxisPlan.contract]
  omega

theorem AxisPlan.contract_length_le {L s x : ℕ} (A : AxisPlan L s x) :
    A.contract.length ≤ A.length := by
  classical
  apply axisLength_contract A.a A.b A.contract.a A.contract.b s x
    _ _ _ _ A.contract_inside.1 A.contract_inside.2
    A.contract.start_bounds A.contract.finish_bounds
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro he
    change (if A.contract.a ∈ A.walls then 1 else 0) = _
    rw [he]
  · intro he
    change (if A.contract.b+1 ∈ A.walls then 1 else 0) = _
    rw [he]

/-- Extrema chosen from the manuscript's exact finite candidate set. -/
theorem AxisPlan.contract_candidates {L s x : ℕ} (A : AxisPlan L s x) :
    A.contract.a ∈ ({s,x} ∪ A.walls ∪ A.walls.image (fun t => t-1)) ∧
    A.contract.b ∈ ({s,x} ∪ A.walls ∪ A.walls.image (fun t => t-1)) := by
  classical
  have hl := Finset.min'_mem (insert s A.walls) (Finset.insert_nonempty s A.walls)
  have hu := Finset.max'_mem (insert s (A.walls.image (fun t => t-1)))
    (Finset.insert_nonempty s _)
  change lowerAnchor s A.walls ∈ insert s A.walls at hl
  change upperAnchor s A.walls ∈ insert s (A.walls.image (fun t => t-1)) at hu
  constructor
  · by_cases h : lowerAnchor s A.walls ≤ x
    · simp only [AxisPlan.contract, min_eq_left h]
      rcases Finset.mem_insert.mp hl with h | h
      · simp [h]
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · simp [AxisPlan.contract, min_eq_right (by omega : x ≤ lowerAnchor s A.walls)]
  · by_cases h : x ≤ upperAnchor s A.walls
    · simp only [AxisPlan.contract, max_eq_left h]
      rcases Finset.mem_insert.mp hu with h | h
      · simp [h]
      · exact Finset.mem_union_right _ h
    · simp [AxisPlan.contract, max_eq_right (by omega : upperAnchor s A.walls ≤ x)]

/-- Contracting a pair preserves all digit assignments and decreases length. -/
noncomputable def PairPlan.contract {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : PairPlan encode c d k where
  X := P.X.contract
  Y := P.Y.contract
  covers := P.covers

theorem PairPlan.contract_length_le {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : P.contract.length ≤ P.length :=
  max_le_max P.X.contract_length_le P.Y.contract_length_le

end FractionalDimension.CarrierGeometry
