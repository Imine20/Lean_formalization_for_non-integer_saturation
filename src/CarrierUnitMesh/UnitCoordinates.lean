import CarrierUnitMesh.CoarseBallComparisons
import Mathlib.Combinatorics.SimpleGraph.Diam

set_option backward.isDefEq.respectTransparency false

/-! SOURCE-ONLY candidate. No Lean execution or kernel acceptance is claimed.
Actual coordinate potentials descend to the two licensed quotients. Every
edge changes their sum by at most one. All global reachability comes from the
previously constructed actual walks, not a supplied metric certificate. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type*} {b : ℕ} {js : List ℕ}

/-- The sum of the two ACTUAL coarse coordinates. -/
def coarseHeight (e : H ≃ DigitWord b js.length) : CarrierVertex js e → ℕ :=
  Quotient.lift (fun p : RawCarrierVertex H js.prod => p.2.1.val+p.2.2.val) (by
    rintro ⟨g,X,Y⟩ ⟨h,X',Y'⟩ he
    change (X,Y)=(X',Y') ∧ SheetCompatible js e g h X.val Y.val at he
    have hx : X = X' := congrArg Prod.fst he.1
    have hy : Y = Y' := congrArg Prod.snd he.1
    subst X'
    subst Y'
    rfl)

@[simp] theorem coarseHeight_mk (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) : coarseHeight e (carrierVertexMk e g X Y)=X.val+Y.val := rfl

/-- The sum of the two ACTUAL refined coordinates. -/
def fineHeight (e : H ≃ DigitWord b js.length) : RefinedVertex js e → ℕ :=
  Quotient.lift (fun p : RefinedRaw H js.prod => p.2.1.val+p.2.2.val) (by
    rintro ⟨g,X,Y⟩ ⟨h,X',Y'⟩ he
    change (X,Y)=(X',Y') ∧ RefinedCompatible js e g h X.val Y.val at he
    have hx : X = X' := congrArg Prod.fst he.1
    have hy : Y = Y' := congrArg Prod.snd he.1
    subst X'
    subst Y'
    rfl)

@[simp] theorem fineHeight_mk (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (2*js.prod+1)) : fineHeight e (refinedMk e g X Y)=X.val+Y.val := rfl

theorem coarseHeight_step_le (e : H ≃ DigitWord b js.length)
    {u v : CarrierVertex js e} (h : (coarseUnitGraph js e).Adj u v) :
    coarseHeight e v ≤ coarseHeight e u+1 := by
  obtain ⟨g,X,Y,X',Y',hu,hv,hs⟩ := h
  rw [←hu,←hv,coarseHeight_mk,coarseHeight_mk]
  unfold UnitStep at hs
  omega

theorem fineHeight_step_le (e : H ≃ DigitWord b js.length)
    {u v : RefinedVertex js e} (h : (refinedUnitGraph js e).Adj u v) :
    fineHeight e v ≤ fineHeight e u+1 := by
  obtain ⟨g,X,Y,X',Y',hu,hv,hs⟩ := h
  rw [←hu,←hv,fineHeight_mk,fineHeight_mk]
  unfold UnitStep at hs
  omega

theorem coarseHeight_walk_le (e : H ≃ DigitWord b js.length)
    {u v : CarrierVertex js e} (p : (coarseUnitGraph js e).Walk u v) :
    coarseHeight e v ≤ coarseHeight e u+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hs := coarseHeight_step_le e h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem fineHeight_walk_le (e : H ≃ DigitWord b js.length)
    {u v : RefinedVertex js e} (p : (refinedUnitGraph js e).Walk u v) :
    fineHeight e v ≤ fineHeight e u+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hs := fineHeight_step_le e h
    simp only [SimpleGraph.Walk.length_cons]
    omega

def boundaryZero (L : ℕ) : Fin (L+1) := ⟨0,Nat.zero_lt_succ L⟩
def boundaryTop (L : ℕ) : Fin (L+1) := ⟨L,Nat.lt_succ_self L⟩

/-- Diagonally opposite genuine coarse vertices need at least2L unit steps. -/
theorem coarse_opposite_corner_distance (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    2*S.length ≤ (coarseUnitGraph S.ratios e).dist
      (carrierVertexMk e g (boundaryZero S.length) (boundaryZero S.length))
      (carrierVertexMk e g (boundaryTop S.length) (boundaryTop S.length)) := by
  letI : Nonempty H := ⟨g⟩
  obtain ⟨p,hp⟩ := (coarse_connected S e).exists_walk_length_eq_dist
    (carrierVertexMk e g (boundaryZero S.length) (boundaryZero S.length))
    (carrierVertexMk e g (boundaryTop S.length) (boundaryTop S.length))
  have hh := coarseHeight_walk_le e p
  simp only [coarseHeight_mk,boundaryZero,boundaryTop] at hh
  omega

/-- Diagonally opposite genuine fine vertices need at least4L unit steps. -/
theorem fine_opposite_corner_distance (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    4*S.length ≤ (refinedUnitGraph S.ratios e).dist
      (refinedMk e g (boundaryZero (2*S.length)) (boundaryZero (2*S.length)))
      (refinedMk e g (boundaryTop (2*S.length)) (boundaryTop (2*S.length))) := by
  letI : Nonempty H := ⟨g⟩
  obtain ⟨p,hp⟩ := (refined_connected S e).exists_walk_length_eq_dist
    (refinedMk e g (boundaryZero (2*S.length)) (boundaryZero (2*S.length)))
    (refinedMk e g (boundaryTop (2*S.length)) (boundaryTop (2*S.length)))
  have hh := fineHeight_walk_le e p
  simp only [fineHeight_mk,boundaryZero,boundaryTop] at hh
  omega

/-- Endpoint-to-center walks plus the actual cell routing give an upper bound. -/
theorem fine_distance_le_twenty_side_add_four (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v w : RefinedVertex S.ratios e) :
    (refinedUnitGraph S.ratios e).dist v w ≤ 20*S.length+4 := by
  letI : Nonempty H := sheet_nonempty_of_refined_vertex e v
  have hv := fine_incident_distance_to_center_le_two e (incidentCell_spec S e v)
  have hw : (refinedUnitGraph S.ratios e).dist (center e (incidentCell S e w)) w ≤ 2 := by
    rw [SimpleGraph.dist_comm]
    exact fine_incident_distance_to_center_le_two e (incidentCell_spec S e w)
  have hc := center_distance_le_four S e (incidentCell S e v) (incidentCell S e w)
  have hj := cellGraph_distance_le_five_side S e (incidentCell S e v) (incidentCell S e w)
  have ht1 := (refined_connected S e).dist_triangle
    (u:=v) (v:=center e (incidentCell S e v)) (w:=w)
  have ht2 := (refined_connected S e).dist_triangle
    (u:=center e (incidentCell S e v)) (v:=center e (incidentCell S e w)) (w:=w)
  omega

theorem fine_diameter_bounds (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    (refinedUnitGraph S.ratios e).Connected ∧
      4*S.length ≤ (refinedUnitGraph S.ratios e).diam ∧
      (refinedUnitGraph S.ratios e).diam ≤ 20*S.length+4 := by
  letI : Nonempty H := ⟨g⟩
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  have hconn := refined_connected S e
  haveI := hconn.nonempty
  have hfinite : (refinedUnitGraph S.ratios e).ediam ≠ ⊤ :=
    ((refinedUnitGraph S.ratios e).connected_iff_ediam_ne_top).mp hconn
  refine ⟨hconn,(fine_opposite_corner_distance S e g).trans
    ((refinedUnitGraph S.ratios e).dist_le_diam hfinite),?_⟩
  obtain ⟨v,w,hvw⟩ := (refinedUnitGraph S.ratios e).exists_dist_eq_diam
  rw [←hvw]
  exact fine_distance_le_twenty_side_add_four S e v w

/-- Surjectivity of floor and actual walk contraction compare the diameters. -/
theorem coarse_diameter_le_fine (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    (coarseUnitGraph S.ratios e).diam ≤ (refinedUnitGraph S.ratios e).diam := by
  letI : Nonempty H := ⟨g⟩
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  have hconn := refined_connected S e
  haveI := hconn.nonempty
  haveI := (coarse_connected S e).nonempty
  have hfinite : (refinedUnitGraph S.ratios e).ediam ≠ ⊤ :=
    ((refinedUnitGraph S.ratios e).connected_iff_ediam_ne_top).mp hconn
  obtain ⟨u,v,huv⟩ := (coarseUnitGraph S.ratios e).exists_dist_eq_diam
  rw [←huv]
  have hd := floor_distance_le S e (doubleVertex e u) (doubleVertex e v)
  simp only [floor_doubleVertex] at hd
  exact hd.trans ((refinedUnitGraph S.ratios e).dist_le_diam hfinite)

theorem coarse_diameter_bounds (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    (coarseUnitGraph S.ratios e).Connected ∧
      2*S.length ≤ (coarseUnitGraph S.ratios e).diam ∧
      (coarseUnitGraph S.ratios e).diam ≤ 20*S.length+4 := by
  letI : Nonempty H := ⟨g⟩
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  have hconn := coarse_connected S e
  haveI := hconn.nonempty
  have hfinite : (coarseUnitGraph S.ratios e).ediam ≠ ⊤ :=
    ((coarseUnitGraph S.ratios e).connected_iff_ediam_ne_top).mp hconn
  exact ⟨hconn,(coarse_opposite_corner_distance S e g).trans
    ((coarseUnitGraph S.ratios e).dist_le_diam hfinite),
    (coarse_diameter_le_fine S e g).trans (fine_diameter_bounds S e g).2.2⟩

/-- The all-point distance estimate yields the actual reverse diameter bound. -/
theorem fine_diameter_le_twice_coarse_add_four (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (g : H) :
    (refinedUnitGraph S.ratios e).diam ≤ 2*(coarseUnitGraph S.ratios e).diam+4 := by
  letI : Nonempty H := ⟨g⟩
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  have hc := coarse_connected S e
  haveI := hc.nonempty
  haveI := (refined_connected S e).nonempty
  have hfinite : (coarseUnitGraph S.ratios e).ediam ≠ ⊤ :=
    ((coarseUnitGraph S.ratios e).connected_iff_ediam_ne_top).mp hc
  obtain ⟨v,w,hvw⟩ := (refinedUnitGraph S.ratios e).exists_dist_eq_diam
  have hd := (fine_floor_distance_comparison S e v w).2
  have hk : (coarseUnitGraph S.ratios e).dist (floorVertex e v) (floorVertex e w) ≤
      (coarseUnitGraph S.ratios e).diam := (coarseUnitGraph S.ratios e).dist_le_diam hfinite
  omega

/-- Empty sheet types produce empty actual quotients, not connected graphs. -/
theorem coarseVertex_isEmpty [IsEmpty H] (e : H ≃ DigitWord b js.length) :
    IsEmpty (CarrierVertex js e) := by
  refine ⟨fun u => ?_⟩
  refine Quotient.inductionOn u ?_
  rintro ⟨g,X,Y⟩
  exact isEmptyElim g

theorem refinedVertex_isEmpty [IsEmpty H] (e : H ≃ DigitWord b js.length) :
    IsEmpty (RefinedVertex js e) := by
  refine ⟨fun u => ?_⟩
  refine Quotient.inductionOn u ?_
  rintro ⟨g,X,Y⟩
  exact isEmptyElim g

/-- The alphabet supplies an actual sheet, so no family nonemptiness is assumed. -/
def encodedBaseSheet (hb : 1≤b) (e : H ≃ DigitWord b js.length) : H :=
  e.symm (fun _ => ⟨0,by omega⟩)

end
end FractionalDimension.CarrierUnitMesh
