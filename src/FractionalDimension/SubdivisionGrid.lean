import FractionalDimension.Subdivision

namespace FractionalDimension.Subdivision

/-- The actual common-neighbor set in one finite square grid. -/
noncomputable def gridCommon {L : ℕ} (x z : Grid L) : Finset (Grid L) := by
  classical
  exact Finset.univ.filter (fun q => gridAdj x q ∧ gridAdj z q)

/-- If both coordinates differ, common neighbors are exactly the two other
corners of a unit square, or there are no common neighbors. -/
theorem gridCommon_eq {L : ℕ} (x z : Grid L)
    (h0 : x.1 ≠ z.1) (h1 : x.2 ≠ z.2) :
    gridCommon x z =
      if near x.1 z.1 ∧ near x.2 z.2 then {(x.1, z.2), (z.1, x.2)} else ∅ := by
  classical
  ext q
  have h0v : (x.1 : ℕ) ≠ z.1 := fun h => h0 (Fin.ext h)
  have h1v : (x.2 : ℕ) ≠ z.2 := fun h => h1 (Fin.ext h)
  by_cases hn : near x.1 z.1 ∧ near x.2 z.2
  · simp only [gridCommon, Finset.mem_filter, Finset.mem_univ, true_and, hn, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    simp only [gridAdj, near, Fin.ext_iff] at *
    omega
  · simp only [gridCommon, Finset.mem_filter, Finset.mem_univ, true_and, hn, ↓reduceIte,
      Finset.notMem_empty, iff_false]
    simp only [gridAdj, near, Fin.ext_iff] at *
    omega

/-- The minimal local even-overlap theorem is proved, not an input field. -/
theorem gridCommon_card_eq_zero_or_two {L : ℕ} (x z : Grid L)
    (h0 : x.1 ≠ z.1) (h1 : x.2 ≠ z.2) :
    (gridCommon x z).card = 0 ∨ (gridCommon x z).card = 2 := by
  classical
  rw [gridCommon_eq x z h0 h1]
  split_ifs
  · right
    have hne : (x.1, z.2) ≠ (z.1, x.2) := by
      intro h
      have heq := congrArg (fun p : Grid L => p.1) h
      exact h0 heq
    simp [hne]
  · exact Or.inl rfl

theorem gridLevel_zero_iff (u v : ℕ) :
    gridLevel u v = 0 ↔ u % 2 = 0 ∧ v % 2 = 0 := by
  unfold gridLevel
  split_ifs <;> simp_all

theorem gridLevel_two_iff (u v : ℕ) :
    gridLevel u v = 2 ↔ u % 2 = 1 ∧ v % 2 = 1 := by
  unfold gridLevel
  split_ifs <;> simp_all

/-- Every local X/Z check pair has even common data support for symbolic L. -/
theorem grid_XZ_common_card_even {L : ℕ} (x z : Grid L)
    (hx : gridLevel x.1 x.2 = 0) (hz : gridLevel z.1 z.2 = 2) :
    Even (gridCommon x z).card := by
  obtain ⟨hx0, hx1⟩ := (gridLevel_zero_iff _ _).mp hx
  obtain ⟨hz0, hz1⟩ := (gridLevel_two_iff _ _).mp hz
  have h0 : x.1 ≠ z.1 := by
    intro h
    have heq := congrArg (fun t : Fin (L + 1) => t.val % 2) h
    omega
  have h1 : x.2 ≠ z.2 := by
    intro h
    have heq := congrArg (fun t : Fin (L + 1) => t.val % 2) h
    omega
  rcases gridCommon_card_eq_zero_or_two x z h0 h1 with h | h <;> rw [h] <;> decide

/-- Thus the actual local binary row dot product is zero for all finite sizes. -/
theorem grid_XZ_overlap_zero {L : ℕ} (x z : Grid L)
    (hx : gridLevel x.1 x.2 = 0) (hz : gridLevel z.1 z.2 = 2) :
    (∑ q : Grid L, (if gridAdj x q then (1 : F2) else 0) *
      (if gridAdj z q then (1 : F2) else 0)) = 0 := by
  classical
  have heven := grid_XZ_common_card_even x z hx hz
  have hsum :
      (∑ q : Grid L, (if gridAdj x q then (1 : F2) else 0) *
        (if gridAdj z q then (1 : F2) else 0)) = ((gridCommon x z).card : F2) := by
    calc
      _ = ∑ q : Grid L, if gridAdj x q ∧ gridAdj z q then (1 : F2) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqx : gridAdj x q <;> by_cases hqz : gridAdj z q <;> simp [hqx, hqz]
      _ = ((gridCommon x z).card : F2) := by
        simpa only [gridCommon] using
          (Finset.sum_boole (fun q : Grid L => gridAdj x q ∧ gridAdj z q) Finset.univ :
            (∑ q : Grid L, if gridAdj x q ∧ gridAdj z q then (1 : F2) else 0) = _)
  rw [hsum]
  obtain ⟨k, hk⟩ := heven
  rw [hk, Nat.cast_add]
  exact CharTwo.add_self_eq_zero _

end FractionalDimension.Subdivision
