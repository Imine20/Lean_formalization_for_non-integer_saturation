import FractionalDimension.TannerSpokeOrientations
import FractionalDimension.FaceCornerRealization

/-!
# Actual face representatives with prescribed boundary orientation

Physical spoke IDs and old data sites are retained. Changing the opposite
check color supplies the missing affine half without changing the qubit.
-/

namespace FractionalDimension.TannerPlacement
open Subdivision

def orientGrid {L : ℕ} (first : Bool) (p : Grid L) : Grid L :=
  if first then p else (p.2,p.1)

def xSpokeGrid (L : ℕ) (t : Fin (L+1)) (first : Bool) : Grid L :=
  orientGrid first (t,0)

def zSpokeGrid (L : ℕ) (t : Fin (L+1)) (first : Bool) : Grid L :=
  orientGrid first (Fin.last L,Fin.rev t)

theorem orientGrid_adj {L : ℕ} (first : Bool) (p q : Grid L) (hpq : gridAdj p q) :
    gridAdj (orientGrid first p) (orientGrid first q) := by
  cases first
  · rcases hpq with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  · exact hpq

theorem affine_orientGrid (side : Side) (L : ℕ) (first : Bool) (p : Grid L) :
    affine side L (orientGrid first p).1.val (orientGrid first p).2.val=
      affine side L p.1.val p.2.val := by
  cases first
  · exact (affine_swap side L p.1.val p.2.val).symm
  · rfl

end FractionalDimension.TannerPlacement

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes TannerSeed

variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem exact_x_spoke_face_representative
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (L : ℕ) (hL : 0<L) (zb : Bool) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (e : XEdge C) (t : Fin (L+1)),
    ∃ f : TannerSubdivision.SquareID a b invI invJ u v r z, ∃ first : Bool,
      C.x f=e.val.1 ∧ (C.z f).1=zb ∧
      site C L (.face f (xSpokeGrid L t first))=site C L (.xEdge e t) := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  dsimp only
  intro e t
  obtain ⟨f,hx,hzcol,hq0|hq1⟩ := TannerSubdivision.supported_x_orientation_occurs
    a b invI invJ u v r z hA hB hr hz e.val.1 e.val.2 zb e.property
  · refine ⟨f,true,hx,hzcol,?_⟩
    change site C L (.face f (t,0))=site C L (.xEdge e t)
    rw [bottom_gluing C L hL]
    have he : (⟨(C.x f,C.q0 f),C.xq0 f⟩ : XEdge C)=e :=
      Subtype.ext (Prod.ext hx hq0)
    rw [he]
  · refine ⟨f,false,hx,hzcol,?_⟩
    change site C L (.face f (0,t))=site C L (.xEdge e t)
    rw [left_gluing C L hL]
    have he : (⟨(C.x f,C.q1 f),C.xq1 f⟩ : XEdge C)=e :=
      Subtype.ext (Prod.ext hx hq1)
    rw [he]

theorem exact_z_spoke_face_representative
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (L : ℕ) (hL : 0<L) (xb : Bool) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (e : ZEdge C) (t : Fin (L+1)),
    ∃ f : TannerSubdivision.SquareID a b invI invJ u v r z, ∃ first : Bool,
      (C.x f).1=xb ∧ C.z f=e.val.1 ∧
      site C L (.face f (zSpokeGrid L t first))=site C L (.zEdge e t) := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  dsimp only
  intro e t
  obtain ⟨f,hxcol,hz,hq0|hq1⟩ := TannerSubdivision.supported_z_orientation_occurs
    a b invI invJ u v r z hA hB hu hv e.val.1 e.val.2 xb e.property
  · refine ⟨f,true,hxcol,hz,?_⟩
    change site C L (.face f (Fin.last L,Fin.rev t))=site C L (.zEdge e t)
    rw [right_gluing C L hL]
    have he : (⟨(C.z f,C.q0 f),C.zq0 f⟩ : ZEdge C)=e :=
      Subtype.ext (Prod.ext hz hq0)
    simp only [he,Fin.rev_rev]
  · refine ⟨f,false,hxcol,hz,?_⟩
    change site C L (.face f (Fin.rev t,Fin.last L))=site C L (.zEdge e t)
    rw [top_gluing C L hL]
    have he : (⟨(C.z f,C.q1 f),C.zq1 f⟩ : ZEdge C)=e :=
      Subtype.ext (Prod.ext hz hq1)
    simp only [he,Fin.rev_rev]

theorem exact_old_data_face_representative
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (L : ℕ) (hL : 0<L) (xb zb : Bool) (old : Face G I J) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∃ f : TannerSubdivision.SquareID a b invI invJ u v r z, ∃ first : Bool,
      (C.x f).1=xb ∧ (C.z f).1=zb ∧
      site C L (.face f (xSpokeGrid L (Fin.last L) first))=site C L (.oldQ old) := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  obtain ⟨f,hx,hzcol,hq0|hq1⟩ := TannerSubdivision.every_orientation_square_occurs
    a b invI invJ u v r z hA hB hu hv hr hz old xb zb
  · refine ⟨f,true,hx,hzcol,?_⟩
    apply (site_eq_iff_key_eq C L _ _).mpr
    change C.q0 f=old at hq0
    simp [xSpokeGrid,orientGrid,rawKey,faceKey,hq0,ne_of_gt hL]
  · refine ⟨f,false,hx,hzcol,?_⟩
    apply (site_eq_iff_key_eq C L _ _).mpr
    change C.q1 f=old at hq1
    simp [xSpokeGrid,orientGrid,rawKey,faceKey,hq1,ne_of_gt hL,ne_of_lt hL]

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.exact_x_spoke_face_representative
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_z_spoke_face_representative
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_old_data_face_representative