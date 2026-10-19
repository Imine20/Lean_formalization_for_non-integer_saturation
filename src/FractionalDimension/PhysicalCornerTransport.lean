import FractionalDimension.PhysicalCheckRows
import FractionalDimension.BoundaryDataRepresentatives

/-! Exact normal-form coordinates and transport of actual face corner checks. -/
namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision
variable {I J U V R ZLoc F : Type*}

theorem qubitPlacement_old_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (hodd : S.length%2=1) (old : TannerSeed.Face (IntegralSheet ell S) I J) :
    let q := qCountSite C S.length hodd (.inl old)
    ((qubitPlacement S ell a b C q).x.val,(qubitPlacement S ell a b C q).y.val)=
      (S.length/2,S.length/2) := by rfl

theorem qubitPlacement_xCount_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (hodd : S.length%2=1) (e : XEdge C) (t : CountCoord S.length 1) :
    let q := qCountSite C S.length hodd (.inr (.inl (e,t)))
    ((qubitPlacement S ell a b C q).x.val,(qubitPlacement S ell a b C q).y.val)=
      ((xSpokeCoordinates e.val.1.1 S.length t.val.val).1/2,
        (xSpokeCoordinates e.val.1.1 S.length t.val.val).2/2) := by
  change ((keyPoint S ell a b C (rawKey C S.length (.xEdge e t.val))).2.1/2,
    (keyPoint S ell a b C (rawKey C S.length (.xEdge e t.val))).2.2/2)=_
  rw [rawKey_xCount C S.length 1 e t]
  rfl

theorem qubitPlacement_zCount_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (hodd : S.length%2=1) (e : ZEdge C) (t : CountCoord S.length 1) :
    let q := qCountSite C S.length hodd (.inr (.inr (.inl (e,t))))
    ((qubitPlacement S ell a b C q).x.val,(qubitPlacement S ell a b C q).y.val)=
      ((zSpokeCoordinates e.val.1.1 S.length t.val.val).1/2,
        (zSpokeCoordinates e.val.1.1 S.length t.val.val).2/2) := by
  change ((keyPoint S ell a b C (rawKey C S.length (.zEdge e t.val))).2.1/2,
    (keyPoint S ell a b C (rawKey C S.length (.zEdge e t.val))).2.2/2)=_
  rw [rawKey_zCount C S.length 1 e t]
  rfl

/-- A physical representative equality transfers a real face-grid neighbor
and exact coordinate equality to an actual incident combined check row. -/
theorem exact_corner_check_of_face_representative
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (q : QSite (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) S.length)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z) (p qc : Grid S.length)
    (hrep : site (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB)
      S.length (.face f p)=q.val)
    (hpq : gridAdj p qc) (X Y : Fin (S.length+1))
    (hcoord : affine (sideOfChecks
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).x f).1
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).z f).1)
        S.length qc.1.val qc.2.val=(2*X.val,2*Y.val)) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∃ w : PhysicalCheck C S.length, physicalCheckEntry C S.length w q=1 ∧
      physicalCheckCenter S ell a b C w=
        carrierVertexMk (integralPrefixEncoding ell S.ratios.length)
          (qubitPlacement S ell a b C q).sheet X Y := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  have hodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hgrid : gridLevel p.1.val p.2.val=1 := by
    have he := congrArg (level C S.length) hrep
    rw [level_face_site C S.length hodd] at he
    exact he.trans q.property
  have hmix : (p.1.val+p.2.val)%2=1 := by
    unfold gridLevel at hgrid
    split_ifs at hgrid <;> omega
  have he : faceDataSite C S.length hodd f p hmix=q := Subtype.ext hrep
  have hw := exact_face_corner_check S ell a b invI invJ u v r z hA hB f p qc hmix hpq X Y hcoord
  change ∃ w : PhysicalCheck C S.length,
    physicalCheckEntry C S.length w (faceDataSite C S.length hodd f p hmix)=1 ∧
    physicalCheckCenter S ell a b C w=carrierVertexMk (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (faceDataSite C S.length hodd f p hmix)).sheet X Y at hw
  rw [he] at hw
  exact hw

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement_old_coordinates
#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement_xCount_coordinates
#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement_zCount_coordinates
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_corner_check_of_face_representative