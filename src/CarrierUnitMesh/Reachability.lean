import CarrierUnitMesh.Incidence

set_option backward.isDefEq.respectTransparency false

/-! Every fine vertex has an actual walk of length at most two to the center
of each incident coarse cell. Connectedness is derived from actual walks. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type*} {b : ℕ} {js : List ℕ}

theorem walk_le_one_of_eq_or_adj {V : Type*} {G : SimpleGraph V} {v w : V}
    (h : v=w ∨ G.Adj v w) : ∃ p : G.Walk v w, p.length ≤ 1 := by
  rcases h with he | ha
  · subst w
    exact ⟨SimpleGraph.Walk.nil,by simp⟩
  · exact ⟨SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil,by simp⟩

theorem fine_incident_center_walk (e : H ≃ DigitWord b js.length)
    {c : Cell H js.prod} {v : RefinedVertex js e} (hc : FineIncident e c v) :
    ∃ p : (refinedUnitGraph js e).Walk v (center e c), p.length ≤ 2 := by
  obtain ⟨X,Y,hcx,hcx',hcy,hcy',hcv⟩ := hc
  have hx : refinedMk e c.sheet X Y = refinedMk e c.sheet (oddX c) Y ∨
      (refinedUnitGraph js e).Adj (refinedMk e c.sheet X Y)
        (refinedMk e c.sheet (oddX c) Y) := by
    by_cases he : X=oddX c
    · exact Or.inl (by rw [he])
    · apply Or.inr
      apply same_sheet_unit_adj
      apply Or.inl
      refine ⟨?_,rfl⟩
      have hn : X.val ≠ 2*c.x.val+1 := by
        intro hh
        exact he (Fin.ext hh)
      dsimp [oddX]
      omega
  have hy : refinedMk e c.sheet (oddX c) Y =
        refinedMk e c.sheet (oddX c) (oddY c) ∨
      (refinedUnitGraph js e).Adj (refinedMk e c.sheet (oddX c) Y)
        (refinedMk e c.sheet (oddX c) (oddY c)) := by
    by_cases he : Y=oddY c
    · exact Or.inl (by rw [he])
    · apply Or.inr
      apply same_sheet_unit_adj
      apply Or.inr
      refine ⟨rfl,?_⟩
      have hn : Y.val ≠ 2*c.y.val+1 := by
        intro hh
        exact he (Fin.ext hh)
      dsimp [oddY]
      omega
  obtain ⟨px,hpx⟩ := walk_le_one_of_eq_or_adj hx
  obtain ⟨py,hpy⟩ := walk_le_one_of_eq_or_adj hy
  refine ⟨(px.append py).copy hcv rfl,?_⟩
  simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append]
  omega

theorem fine_incident_distance_to_center_le_two (e : H ≃ DigitWord b js.length)
    {c : Cell H js.prod} {v : RefinedVertex js e} (hc : FineIncident e c v) :
    (refinedUnitGraph js e).dist v (center e c) ≤ 2 := by
  obtain ⟨p,hp⟩ := fine_incident_center_walk e hc
  exact (SimpleGraph.dist_le p).trans hp

theorem refined_connected (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) [Nonempty H] :
    (refinedUnitGraph S.ratios e).Connected := by
  let g : H := Classical.choice inferInstance
  let c : Cell H S.length := ⟨g,⟨0,S.length_pos⟩,⟨0,S.length_pos⟩⟩
  letI : Nonempty (RefinedVertex S.ratios e) := ⟨center e c⟩
  refine ⟨?_⟩
  intro v w
  obtain ⟨p,_⟩ := fine_incident_center_walk e (incidentCell_spec S e v)
  obtain ⟨q,_⟩ := fine_incident_center_walk e (incidentCell_spec S e w)
  obtain ⟨r⟩ := centers_reachable S e (incidentCell S e v) (incidentCell S e w)
  exact ⟨(p.append r).append q.reverse⟩

theorem incidentCell_distance_le (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) [Nonempty H]
    (v w : RefinedVertex S.ratios e) :
    (cellGraph S.ratios e).dist (incidentCell S e v) (incidentCell S e w) ≤
      (refinedUnitGraph S.ratios e).dist v w :=
  MetricTransport.dist_le_of_adj_or_eq (incidentCell S e)
    (fun h => incidentCell_adj_or_eq S e h) (refined_connected S e v w)

end
end FractionalDimension.CarrierUnitMesh
