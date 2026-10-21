import CarrierUnitMesh.Refined

set_option backward.isDefEq.respectTransparency false

/-! Genuine fine-cell incidence and the coefficient-one metric projection.
The quotient graph and original cell graph are the previously defined objects. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1200000

variable {H : Type*} {b : ℕ} {js : List ℕ}

def FineIncident (e : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (v : RefinedVertex js e) : Prop :=
  ∃ X Y : Fin (2*js.prod+1),
    2*c.x.val ≤ X.val ∧ X.val ≤ 2*c.x.val+2 ∧
    2*c.y.val ≤ Y.val ∧ Y.val ≤ 2*c.y.val+2 ∧ refinedMk e c.sheet X Y=v

theorem compatible_at_coarse_corner {e : H ≃ DigitWord b js.length}
    {g h : H} {X Y U V : ℕ} (hs : RefinedCompatible js e g h X Y)
    (hx : X=2*U ∨ X%2=1) (hy : Y=2*V ∨ Y%2=1) :
    SheetCompatible js e g h U V := by
  intro i hu hv
  apply hs i
  · rintro ⟨t,ht,he⟩
    rcases hx with hx | hx
    · have hh : t=U := by omega
      exact hu (hh ▸ ht)
    · omega
  · rintro ⟨t,ht,he⟩
    rcases hy with hy | hy
    · have hh : t=V := by omega
      exact hv (hh ▸ ht)
    · omega

theorem axis_common_same (a b x : ℕ)
    (ha : 2*a ≤ x) (ha' : x ≤ 2*a+2)
    (hb : 2*b ≤ x) (hb' : x ≤ 2*b+2) :
    ∃ u, a ≤ u ∧ u ≤ a+1 ∧ b ≤ u ∧ u ≤ b+1 ∧ (x=2*u ∨ x%2=1) := by
  refine ⟨x/2,?_⟩
  omega

theorem axis_common_step (a b x y : ℕ)
    (ha : 2*a ≤ x) (ha' : x ≤ 2*a+2)
    (hb : 2*b ≤ y) (hb' : y ≤ 2*b+2) (hs : x+1=y ∨ y+1=x) :
    ∃ u, a ≤ u ∧ u ≤ a+1 ∧ b ≤ u ∧ u ≤ b+1 ∧
      (x=2*u ∨ x%2=1) ∧ (y=2*u ∨ y%2=1) := by
  by_cases hx : x%2=0
  · refine ⟨x/2,?_⟩
    omega
  · refine ⟨y/2,?_⟩
    omega

theorem common_corner_of_fine_step {L : ℕ} (c d : Cell H L)
    (X Y X' Y' : ℕ)
    (hcx : 2*c.x.val ≤ X) (hcx' : X ≤ 2*c.x.val+2)
    (hcy : 2*c.y.val ≤ Y) (hcy' : Y ≤ 2*c.y.val+2)
    (hdx : 2*d.x.val ≤ X') (hdx' : X' ≤ 2*d.x.val+2)
    (hdy : 2*d.y.val ≤ Y') (hdy' : Y' ≤ 2*d.y.val+2)
    (hs : UnitStep X Y X' Y') :
    ∃ U V, CornerOf c U V ∧ CornerOf d U V ∧
      (X=2*U ∨ X%2=1) ∧ (Y=2*V ∨ Y%2=1) ∧
      (X'=2*U ∨ X'%2=1) ∧ (Y'=2*V ∨ Y'%2=1) := by
  rcases hs with ⟨hs,rfl⟩ | ⟨rfl,hs⟩
  · obtain ⟨U,hU0,hU1,hU2,hU3,hX,hX'⟩ :=
      axis_common_step c.x.val d.x.val X X' hcx hcx' hdx hdx' hs
    obtain ⟨V,hV0,hV1,hV2,hV3,hY⟩ :=
      axis_common_same c.y.val d.y.val Y hcy hcy' hdy hdy'
    exact ⟨U,V,⟨hU0,hU1,hV0,hV1⟩,⟨hU2,hU3,hV2,hV3⟩,hX,hY,hX',hY⟩
  · obtain ⟨U,hU0,hU1,hU2,hU3,hX⟩ :=
      axis_common_same c.x.val d.x.val X hcx hcx' hdx hdx'
    obtain ⟨V,hV0,hV1,hV2,hV3,hY,hY'⟩ :=
      axis_common_step c.y.val d.y.val Y Y' hcy hcy' hdy hdy' hs
    exact ⟨U,V,⟨hU0,hU1,hV0,hV1⟩,⟨hU2,hU3,hV2,hV3⟩,hX,hY,hX,hY'⟩

theorem fine_incident_unit_adj_or_eq (e : H ≃ DigitWord b js.length)
    {v w : RefinedVertex js e} {c d : Cell H js.prod}
    (hvw : (refinedUnitGraph js e).Adj v w)
    (hc : FineIncident e c v) (hd : FineIncident e d w) :
    c=d ∨ (cellGraph js e).Adj c d := by
  obtain ⟨g,X,Y,X',Y',hv,hw,hstep⟩ := hvw
  obtain ⟨CX,CY,hcx,hcx',hcy,hcy',hcv⟩ := hc
  obtain ⟨DX,DY,hdx,hdx',hdy,hdy',hdw⟩ := hd
  obtain ⟨hCX,hCY,hcs⟩ := (refinedMk_eq_iff e c.sheet g CX CY X Y).mp (hcv.trans hv.symm)
  subst CX
  subst CY
  obtain ⟨hDX,hDY,hds⟩ := (refinedMk_eq_iff e d.sheet g DX DY X' Y').mp (hdw.trans hw.symm)
  subst DX
  subst DY
  obtain ⟨U,V,hcu,hdu,hX,hY,hX',hY'⟩ := common_corner_of_fine_step c d
    X.val Y.val X'.val Y'.val hcx hcx' hcy hcy' hdx hdx' hdy hdy' hstep
  have hs : SheetCompatible js e c.sheet d.sheet U V :=
    sheetCompatible_trans (compatible_at_coarse_corner hcs hX hY)
      (sheetCompatible_symm (compatible_at_coarse_corner hds hX' hY'))
  by_cases he : c=d
  · exact Or.inl he
  · exact Or.inr ⟨he,U,V,hcu,hdu,hs⟩

/-- The local comparison shares a genuine OLD quotient corner, not an assumed
coarse adjacency or a newly postulated identification. -/
theorem fine_incident_unit_common_vertex (e : H ≃ DigitWord b js.length)
    {v w : RefinedVertex js e} {c d : Cell H js.prod}
    (hvw : (refinedUnitGraph js e).Adj v w)
    (hc : FineIncident e c v) (hd : FineIncident e d w) :
    ∃ z : CarrierVertex js e, CellIncident e c z ∧ CellIncident e d z := by
  rcases fine_incident_unit_adj_or_eq e hvw hc hd with he | ha
  · subst d
    let X : Fin (js.prod+1) := ⟨c.x.val,by have := c.x.isLt; omega⟩
    let Y : Fin (js.prod+1) := ⟨c.y.val,by have := c.y.isLt; omega⟩
    have hz : CellIncident e c (carrierVertexMk e c.sheet X Y) :=
      ⟨X,Y,⟨le_rfl,Nat.le_succ _,le_rfl,Nat.le_succ _⟩,rfl⟩
    exact ⟨carrierVertexMk e c.sheet X Y,hz,hz⟩
  · obtain ⟨_,z,hcz,hdz⟩ := (cellGraph_adj_iff_common_vertex e c d).mp ha
    exact ⟨z,hcz,hdz⟩

theorem fineIncident_center (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    FineIncident e c (center e c) := by
  refine ⟨oddX c,oddY c,?_,?_,?_,?_,rfl⟩ <;> dsimp [oddX,oddY] <;> omega

theorem fineIncident_center_eq (e : H ≃ DigitWord b js.length) {c d : Cell H js.prod}
    (hc : FineIncident e c (center e d)) : c=d := by
  obtain ⟨X,Y,hcx,hcx',hcy,hcy',he⟩ := hc
  obtain ⟨rfl,rfl,hs⟩ := (refinedMk_eq_iff e c.sheet d.sheet X Y (oddX d) (oddY d)).mp he
  have hx : c.x=d.x := Fin.ext (by dsimp [oddX] at hcx hcx'; omega)
  have hy : c.y=d.y := Fin.ext (by dsimp [oddY] at hcy hcy'; omega)
  have hg : c.sheet=d.sheet := by
    apply e.injective
    funext i
    exact hs i (not_refinedGate_odd js i d.x.val) (not_refinedGate_odd js i d.y.val)
  exact Cell.ext hg hx hy

theorem every_refined_vertex_incident (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) :
    ∃ c : Cell H S.length, FineIncident e c v := by
  refine Quotient.inductionOn v ?_
  rintro ⟨g,X,Y⟩
  let x : Fin S.length := ⟨min (X.val/2) (S.length-1),by
    have := S.length_pos
    omega⟩
  let y : Fin S.length := ⟨min (Y.val/2) (S.length-1),by
    have := S.length_pos
    omega⟩
  have hL := S.length_pos
  have hX := X.isLt
  have hY := Y.isLt
  refine ⟨⟨g,x,y⟩,X,Y,?_,?_,?_,?_,rfl⟩ <;> dsimp [x,y,SubdivisionData.length] at * <;> omega

def incidentCell (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (v : RefinedVertex S.ratios e) : Cell H S.length :=
  Classical.choose (every_refined_vertex_incident S e v)

theorem incidentCell_spec (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (v : RefinedVertex S.ratios e) : FineIncident e (incidentCell S e v) v :=
  Classical.choose_spec (every_refined_vertex_incident S e v)

theorem incidentCell_center (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) : incidentCell S e (center e c)=c :=
  fineIncident_center_eq e (incidentCell_spec S e (center e c))

theorem incidentCell_adj_or_eq (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    {v w : RefinedVertex S.ratios e} (h : (refinedUnitGraph S.ratios e).Adj v w) :
    incidentCell S e v=incidentCell S e w ∨
      (cellGraph S.ratios e).Adj (incidentCell S e v) (incidentCell S e w) :=
  fine_incident_unit_adj_or_eq e h (incidentCell_spec S e v) (incidentCell_spec S e w)

theorem center_distance_ge_cell (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) [Nonempty H] (c d : Cell H S.length) :
    (cellGraph S.ratios e).dist c d ≤
      (refinedUnitGraph S.ratios e).dist (center e c) (center e d) := by
  have h := MetricTransport.dist_le_of_adj_or_eq (incidentCell S e)
    (fun h => incidentCell_adj_or_eq S e h) (centers_reachable S e c d)
  simpa only [incidentCell_center] using h

/-- Exact printed center comparison, derived for the literal unit mesh. -/
theorem center_distance_comparison (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) [Nonempty H] (c d : Cell H S.length) :
    (cellGraph S.ratios e).dist c d ≤
        (refinedUnitGraph S.ratios e).dist (center e c) (center e d) ∧
      (refinedUnitGraph S.ratios e).dist (center e c) (center e d) ≤
        4*(cellGraph S.ratios e).dist c d :=
  ⟨center_distance_ge_cell S e c d,center_distance_le_four S e c d⟩

end
end FractionalDimension.CarrierUnitMesh