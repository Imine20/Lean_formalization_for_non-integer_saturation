import CarrierUnitMesh.CoarseMaps

/-! Candidate actual walk transfer between the literal coarse and refined
unit meshes. Connectivity is constructed from walks, never from distance zero.
Source-only pending native verification. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} {b : ℕ} {js : List ℕ}

/-- Each actual coarse unit edge is refined into exactly two actual fine edges. -/
theorem coarse_unit_double_walk (e : H ≃ DigitWord b js.length)
    {u v : CarrierVertex js e} (h : (coarseUnitGraph js e).Adj u v) :
    ∃ p : (refinedUnitGraph js e).Walk (doubleVertex e u) (doubleVertex e v), p.length=2 := by
  obtain ⟨g,X,Y,X',Y',hu,hv,hs⟩ := h
  rw [←hu,←hv]
  change ∃ p : (refinedUnitGraph js e).Walk
    (refinedMk e g (twiceFin X) (twiceFin Y))
    (refinedMk e g (twiceFin X') (twiceFin Y')), p.length=2
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have he : Y=Y' := Fin.ext hy
    subst Y'
    let M : Fin (2*js.prod+1) := ⟨X.val+X'.val,by
      have := X.isLt
      have := X'.isLt
      omega⟩
    have h1 : UnitStep (twiceFin X).val (twiceFin Y).val M.val (twiceFin Y).val := by
      apply Or.inl
      refine ⟨?_,rfl⟩
      dsimp [twiceFin,M]
      omega
    have h2 : UnitStep M.val (twiceFin Y).val (twiceFin X').val (twiceFin Y).val := by
      apply Or.inl
      refine ⟨?_,rfl⟩
      dsimp [twiceFin,M]
      omega
    exact ⟨SimpleGraph.Walk.cons (same_sheet_unit_adj e g _ _ _ _ h1)
      (SimpleGraph.Walk.cons (same_sheet_unit_adj e g _ _ _ _ h2) SimpleGraph.Walk.nil),by simp⟩
  · have he : X=X' := Fin.ext hx
    subst X'
    let M : Fin (2*js.prod+1) := ⟨Y.val+Y'.val,by
      have := Y.isLt
      have := Y'.isLt
      omega⟩
    have h1 : UnitStep (twiceFin X).val (twiceFin Y).val (twiceFin X).val M.val := by
      apply Or.inr
      refine ⟨rfl,?_⟩
      dsimp [twiceFin,M]
      omega
    have h2 : UnitStep (twiceFin X).val M.val (twiceFin X).val (twiceFin Y').val := by
      apply Or.inr
      refine ⟨rfl,?_⟩
      dsimp [twiceFin,M]
      omega
    exact ⟨SimpleGraph.Walk.cons (same_sheet_unit_adj e g _ _ _ _ h1)
      (SimpleGraph.Walk.cons (same_sheet_unit_adj e g _ _ _ _ h2) SimpleGraph.Walk.nil),by simp⟩

theorem lift_coarse_unit_walk (e : H ≃ DigitWord b js.length)
    {u v : CarrierVertex js e} (p : (coarseUnitGraph js e).Walk u v) :
    ∃ q : (refinedUnitGraph js e).Walk (doubleVertex e u) (doubleVertex e v),
      q.length=2*p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil,by simp⟩
  | cons h p ih =>
    obtain ⟨q,hq⟩ := coarse_unit_double_walk e h
    obtain ⟨r,hr⟩ := ih
    refine ⟨q.append r,?_⟩
    simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,hq,hr]
    omega

/-- Actual fine walks project to actual coarse walks; no metric is used to
construct this connectivity proof. -/
theorem coarse_connected (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) [Nonempty H] :
    (coarseUnitGraph S.ratios e).Connected := by
  have hFine := refined_connected S e
  let v : RefinedVertex S.ratios e := Classical.choice hFine.nonempty
  letI : Nonempty (CarrierVertex S.ratios e) := ⟨floorVertex e v⟩
  refine ⟨?_⟩
  intro u w
  obtain ⟨p⟩ := hFine (doubleVertex e u) (doubleVertex e w)
  obtain ⟨q,_⟩ := MetricTransport.exists_walk_of_adj_or_eq (floorVertex e)
    (fun h => floorVertex_adj_or_eq e h) p
  exact ⟨q.copy (floor_doubleVertex e u) (floor_doubleVertex e w)⟩

/-- True projection contraction, with source reachability derived internally. -/
theorem floor_distance_le (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v w : RefinedVertex S.ratios e) :
    (coarseUnitGraph S.ratios e).dist (floorVertex e v) (floorVertex e w) ≤
      (refinedUnitGraph S.ratios e).dist v w := by
  letI : Nonempty H := sheet_nonempty_of_coarse_vertex e (floorVertex e v)
  exact MetricTransport.dist_le_of_adj_or_eq (floorVertex e)
    (fun h => floorVertex_adj_or_eq e h) (refined_connected S e v w)

/-- Doubling changes actual distances by at most two, using an actual shortest
coarse walk and its explicit two-edge-per-step refinement. -/
theorem double_distance_le_two (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (u v : CarrierVertex S.ratios e) :
    (refinedUnitGraph S.ratios e).dist (doubleVertex e u) (doubleVertex e v) ≤
      2*(coarseUnitGraph S.ratios e).dist u v := by
  letI : Nonempty H := sheet_nonempty_of_coarse_vertex e u
  obtain ⟨p,hp⟩ := (coarse_connected S e).exists_walk_length_eq_dist u v
  obtain ⟨q,hq⟩ := lift_coarse_unit_walk e p
  calc
    _ ≤ q.length := SimpleGraph.dist_le q
    _ = _ := by rw [hq,hp]

/-- Literal coarse-versus-refined distance comparison, with no supplied
connectedness/metric/group-label certificate and no finiteness premise. -/
theorem double_distance_comparison (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (u v : CarrierVertex S.ratios e) :
    (coarseUnitGraph S.ratios e).dist u v ≤
        (refinedUnitGraph S.ratios e).dist (doubleVertex e u) (doubleVertex e v) ∧
      (refinedUnitGraph S.ratios e).dist (doubleVertex e u) (doubleVertex e v) ≤
        2*(coarseUnitGraph S.ratios e).dist u v := by
  refine ⟨?_,double_distance_le_two S e u v⟩
  have h := floor_distance_le S e (doubleVertex e u) (doubleVertex e v)
  simpa only [floor_doubleVertex] using h

end
end FractionalDimension.CarrierUnitMesh
