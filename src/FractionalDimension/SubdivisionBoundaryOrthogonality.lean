import FractionalDimension.SubdivisionEdgeNeighbors

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- Old X and a strict subdivided Z edge have no physical common neighbor. -/
theorem oldX_zEdge_no_common (C : TannerSquares X Q Z F) (L : ℕ) (hL : 1 < L)
    (x : X) (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (w : Site C L) :
    ¬ (UnitAdj C L (site C L (.oldX x)) w ∧
      UnitAdj C L (site C L (.zEdge e t)) w) := by
  have hLp : 0 < L := by omega
  have hfirst : (1 : ℕ) ≠ L := by omega
  rintro ⟨hxw, hzw⟩
  obtain ⟨a, _, rfl⟩ := (oldX_unitAdj_iff C L hLp x w).mp hxw
  have hkfirst : rawKey C L (.xEdge a (firstStep L hLp)) =
      VertexKey.xEdge a.val.1 a.val.2 1 := by simp [rawKey, firstStep, hfirst]
  rcases (zEdge_unitAdj_iff C L hLp e t ht0 htL _).mp hzw with h | h | h
  · obtain ⟨s, _, hs⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hs
    rw [hkfirst] at hk
    dsimp only [rawKey] at hk
    split_ifs at hk
  · obtain ⟨f, _, _, hf⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hf
    rw [hkfirst] at hk
    have hu0 : 0 < (Fin.rev (firstStep L hLp) : ℕ) := by simp only [Fin.val_rev]; change 0 < L + 1 - 1 - 1; omega
    have huL : (Fin.rev (firstStep L hLp) : ℕ) < L := by simp only [Fin.val_rev]; change L + 1 - 1 - 1 < L; omega
    have hv0 : 0 < (Fin.rev t : ℕ) := by simp only [Fin.val_rev]; omega
    have hvL : (Fin.rev t : ℕ) < L := by simp only [Fin.val_rev]; omega
    change VertexKey.xEdge _ _ 1 = faceKey C L f _ _ at hk
    rw [strict_interior_key C L f _ _ hu0 hv0 huL hvL] at hk
    cases hk
  · obtain ⟨f, _, _, hf⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hf
    rw [hkfirst] at hk
    have hu0 : 0 < (Fin.rev t : ℕ) := by simp only [Fin.val_rev]; omega
    have huL : (Fin.rev t : ℕ) < L := by simp only [Fin.val_rev]; omega
    have hv0 : 0 < (Fin.rev (firstStep L hLp) : ℕ) := by simp only [Fin.val_rev]; change 0 < L + 1 - 1 - 1; omega
    have hvL : (Fin.rev (firstStep L hLp) : ℕ) < L := by simp only [Fin.val_rev]; change L + 1 - 1 - 1 < L; omega
    change VertexKey.xEdge _ _ 1 = faceKey C L f _ _ at hk
    rw [strict_interior_key C L f _ _ hu0 hv0 huL hvL] at hk
    cases hk

/-- A strict subdivided X edge and old Z have no physical common neighbor. -/
theorem xEdge_oldZ_no_common (C : TannerSquares X Q Z F) (L : ℕ) (hL : 1 < L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (z : Z) (w : Site C L) :
    ¬ (UnitAdj C L (site C L (.xEdge e t)) w ∧
      UnitAdj C L (site C L (.oldZ z)) w) := by
  have hLp : 0 < L := by omega
  have hfirst : (1 : ℕ) ≠ L := by omega
  rintro ⟨hxw, hzw⟩
  obtain ⟨a, _, rfl⟩ := (oldZ_unitAdj_iff C L hLp z w).mp hzw
  have hkfirst : rawKey C L (.zEdge a (firstStep L hLp)) =
      VertexKey.zEdge a.val.1 a.val.2 1 := by simp [rawKey, firstStep, hfirst]
  rcases (xEdge_unitAdj_iff C L hLp e t ht0 htL _).mp hxw with h | h | h
  · obtain ⟨s, _, hs⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hs
    rw [hkfirst] at hk
    dsimp only [rawKey] at hk
    split_ifs at hk
  · obtain ⟨f, _, _, hf⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hf
    rw [hkfirst] at hk
    change VertexKey.zEdge _ _ 1 = faceKey C L f t (firstStep L hLp) at hk
    rw [strict_interior_key C L f _ _ ht0 (by change 0 < 1; omega) htL
      (by change 1 < L; exact hL)] at hk
    cases hk
  · obtain ⟨f, _, _, hf⟩ := h
    have hk := (site_eq_iff_key_eq C L _ _).mp hf
    rw [hkfirst] at hk
    change VertexKey.zEdge _ _ 1 = faceKey C L f (firstStep L hLp) t at hk
    rw [strict_interior_key C L f _ _ (by change 0 < 1; omega) ht0
      (by change 1 < L; exact hL) htL] at hk
    cases hk

section FiniteOverlap
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The old-X by strict-Z-edge block of the physical row product vanishes. -/
theorem oldX_zEdge_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 1 < L) (x : XSite C L) (z : ZSite C L) (ox : X)
    (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hx : x.val = site C L (.oldX ox)) (hz : z.val = site C L (.zEdge e t)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  change (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0) = 0
  rw [hx, hz]
  have hn := oldX_zEdge_no_common C L hL ox e t ht0 htL q.val
  by_cases hq : UnitAdj C L (site C L (.oldX ox)) q.val
  · have hzq : ¬ UnitAdj C L (site C L (.zEdge e t)) q.val := fun hzq => hn ⟨hq, hzq⟩
    simp [hq, hzq]
  · simp [hq]

/-- The strict-X-edge by old-Z block of the physical row product vanishes. -/
theorem xEdge_oldZ_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 1 < L) (x : XSite C L) (z : ZSite C L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (oz : Z)
    (hx : x.val = site C L (.xEdge e t)) (hz : z.val = site C L (.oldZ oz)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  change (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0) = 0
  rw [hx, hz]
  have hn := xEdge_oldZ_no_common C L hL e t ht0 htL oz q.val
  by_cases hq : UnitAdj C L (site C L (.xEdge e t)) q.val
  · have hzq : ¬ UnitAdj C L (site C L (.oldZ oz)) q.val := fun hzq => hn ⟨hq, hzq⟩
    simp [hq, hzq]
  · simp [hq]

end FiniteOverlap
end FractionalDimension.Subdivision