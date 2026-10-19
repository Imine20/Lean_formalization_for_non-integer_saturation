import FractionalDimension.PhysicalCornerTransport
import FractionalDimension.AffineBoundaryCorners

/-! Every original data and spoke qubit has actual checks at all carrier corners. -/
namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes
variable {I J U V R ZLoc : Type*}

section Exact
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C" => TannerSubdivision.exactSquares a b invI invJ u v r z hA hB

/-- Both genuine incident face orientations supply all four corners of each
strict X-oriented spoke data site. -/
theorem exact_xCount_corner_check
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (hodd : S.length%2=1) (e : XEdge C) (t : CountCoord S.length 1)
    (vtx : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length))
    (hinc : CellIncident (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (qCountSite C S.length hodd (.inr (.inl (e,t))))) vtx) :
    ∃ w : PhysicalCheck C S.length,
      physicalCheckEntry C S.length w (qCountSite C S.length hodd (.inr (.inl (e,t))))=1 ∧
      physicalCheckCenter S ell a b C w=vtx := by
  let q := qCountSite C S.length hodd (.inr (.inl (e,t)))
  obtain ⟨X,Y,hc,hvtx⟩ := hinc
  have hxy := qubitPlacement_xCount_coordinates S ell a b C hodd e t
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  dsimp only at hx hy
  change (qubitPlacement S ell a b C q).x.val≤X.val ∧
    X.val≤(qubitPlacement S ell a b C q).x.val+1 ∧
    (qubitPlacement S ell a b C q).y.val≤Y.val ∧
    Y.val≤(qubitPlacement S ell a b C q).y.val+1 at hc
  rw [hx,hy] at hc
  obtain ⟨zb,qc,hpq,hcoord⟩ := xSpoke_corner_has_neighbor e.val.1.1 S.length t.val
    t.property.1 t.property.2.1 t.property.2.2 X.val Y.val hc
  obtain ⟨f,first,hX,hZ,hrep⟩ := exact_x_spoke_face_representative a b invI invJ u v r z hA hB
    hr hz S.length S.length_pos zb e t.val
  change (C).x f=e.val.1 at hX
  change ((C).z f).1=zb at hZ
  change site C S.length (.face f (orientGrid first (t.val,0)))=q.val at hrep
  have hcoord' : affine (sideOfChecks ((C).x f).1 ((C).z f).1) S.length
      (orientGrid first qc).1.val (orientGrid first qc).2.val=(2*X.val,2*Y.val) := by
    rw [affine_orientGrid,hX,hZ]
    exact hcoord
  obtain ⟨w,hw,hcenter⟩ := exact_corner_check_of_face_representative S ell a b invI invJ u v r z hA hB
    q f (orientGrid first (t.val,0)) (orientGrid first qc) hrep
    (orientGrid_adj first _ _ hpq) X Y hcoord'
  exact ⟨w,hw,hcenter.trans hvtx⟩

/-- The two genuine X-color orientations cover all corners along each
strict Z-oriented spoke, with the original parameter reversal retained. -/
theorem exact_zCount_corner_check
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hodd : S.length%2=1) (e : ZEdge C) (t : CountCoord S.length 1)
    (vtx : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length))
    (hinc : CellIncident (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (qCountSite C S.length hodd (.inr (.inr (.inl (e,t)))))) vtx) :
    ∃ w : PhysicalCheck C S.length,
      physicalCheckEntry C S.length w (qCountSite C S.length hodd (.inr (.inr (.inl (e,t)))))=1 ∧
      physicalCheckCenter S ell a b C w=vtx := by
  let q := qCountSite C S.length hodd (.inr (.inr (.inl (e,t))))
  obtain ⟨X,Y,hc,hvtx⟩ := hinc
  have hxy := qubitPlacement_zCount_coordinates S ell a b C hodd e t
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  dsimp only at hx hy
  change (qubitPlacement S ell a b C q).x.val≤X.val ∧
    X.val≤(qubitPlacement S ell a b C q).x.val+1 ∧
    (qubitPlacement S ell a b C q).y.val≤Y.val ∧
    Y.val≤(qubitPlacement S ell a b C q).y.val+1 at hc
  rw [hx,hy] at hc
  obtain ⟨xb,qc,hpq,hcoord⟩ := zSpoke_corner_has_neighbor e.val.1.1 S.length t.val
    t.property.1 t.property.2.1 t.property.2.2 X.val Y.val hc
  obtain ⟨f,first,hX,hZ,hrep⟩ := exact_z_spoke_face_representative a b invI invJ u v r z hA hB
    hu hv S.length S.length_pos xb e t.val
  change ((C).x f).1=xb at hX
  change (C).z f=e.val.1 at hZ
  change site C S.length (.face f (orientGrid first (Fin.last S.length,Fin.rev t.val)))=q.val at hrep
  have hcoord' : affine (sideOfChecks ((C).x f).1 ((C).z f).1) S.length
      (orientGrid first qc).1.val (orientGrid first qc).2.val=(2*X.val,2*Y.val) := by
    rw [affine_orientGrid,hX,hZ]
    exact hcoord
  obtain ⟨w,hw,hcenter⟩ := exact_corner_check_of_face_representative S ell a b invI invJ u v r z hA hB
    q f (orientGrid first (Fin.last S.length,Fin.rev t.val)) (orientGrid first qc) hrep
    (orientGrid_adj first _ _ hpq) X Y hcoord'
  exact ⟨w,hw,hcenter.trans hvtx⟩

/-- Actual old data sites obtain all carrier corners from their four genuine
original check-color orientations, including subdivision size one. -/
theorem exact_old_corner_check
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (hodd : S.length%2=1) (old : TannerSeed.Face (IntegralSheet ell S) I J)
    (vtx : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length))
    (hinc : CellIncident (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (qCountSite C S.length hodd (.inl old))) vtx) :
    ∃ w : PhysicalCheck C S.length,
      physicalCheckEntry C S.length w (qCountSite C S.length hodd (.inl old))=1 ∧
      physicalCheckCenter S ell a b C w=vtx := by
  let q := qCountSite C S.length hodd (.inl old)
  obtain ⟨X,Y,hc,hvtx⟩ := hinc
  have hxy := qubitPlacement_old_coordinates S ell a b C hodd old
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  dsimp only at hx hy
  change (qubitPlacement S ell a b C q).x.val≤X.val ∧
    X.val≤(qubitPlacement S ell a b C q).x.val+1 ∧
    (qubitPlacement S ell a b C q).y.val≤Y.val ∧
    Y.val≤(qubitPlacement S ell a b C q).y.val+1 at hc
  rw [hx,hy] at hc
  obtain ⟨xb,zb,qc,hpq,hcoord⟩ := oldQ_corner_has_neighbor S.length hodd X.val Y.val hc
  obtain ⟨f,first,hX,hZ,hrep⟩ := exact_old_data_face_representative a b invI invJ u v r z hA hB
    hu hv hr hz S.length S.length_pos xb zb old
  change ((C).x f).1=xb at hX
  change ((C).z f).1=zb at hZ
  change site C S.length (.face f (orientGrid first (Fin.last S.length,0)))=q.val at hrep
  have hcoord' : affine (sideOfChecks ((C).x f).1 ((C).z f).1) S.length
      (orientGrid first qc).1.val (orientGrid first qc).2.val=(2*X.val,2*Y.val) := by
    rw [affine_orientGrid,hX,hZ]
    exact hcoord
  obtain ⟨w,hw,hcenter⟩ := exact_corner_check_of_face_representative S ell a b invI invJ u v r z hA hB
    q f (orientGrid first (Fin.last S.length,0)) (orientGrid first qc) hrep
    (orientGrid_adj first _ _ hpq) X Y hcoord'
  exact ⟨w,hw,hcenter.trans hvtx⟩

end Exact
end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.exact_xCount_corner_check
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_zCount_corner_check
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_old_corner_check