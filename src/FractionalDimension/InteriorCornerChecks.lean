import FractionalDimension.PhysicalCheckRows
import FractionalDimension.AffineCheckCorners

/-! Every actual strict face-interior qubit has a check at each carrier corner. -/
namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision
variable {I J U V R ZLoc : Type*}

theorem exact_interior_corner_check
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z)
    (p : Grid S.length) (hp : StrictInterior p) (hmix : (p.1.val+p.2.val)%2=1) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    let q := faceDataSite C S.length (by obtain ⟨k,hk⟩ := S.length_odd; omega) f p hmix
    ∀ vtx : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length),
      CellIncident (integralPrefixEncoding ell S.ratios.length) (qubitPlacement S ell a b C q) vtx →
      ∃ w : PhysicalCheck C S.length, physicalCheckEntry C S.length w q=1 ∧
        physicalCheckCenter S ell a b C w=vtx := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  dsimp only
  intro vtx hinc
  obtain ⟨X,Y,hc,hvtx⟩ := hinc
  rw [qubitPlacement_faceDataSite] at hc
  have hc' : CornerOf (affineDataCell (sideOfChecks (C.x f).1 (C.z f).1)
      S.length () p hmix) X.val Y.val := hc
  obtain ⟨qc,hpq,hcoord⟩ := affine_corner_has_neighbor
    (sideOfChecks (C.x f).1 (C.z f).1) S.length p hp hmix X.val Y.val hc'
  obtain ⟨w,hw,hcenter⟩ := exact_face_corner_check S ell a b invI invJ u v r z hA hB
    f p qc hmix hpq X Y hcoord
  exact ⟨w,hw,hcenter.trans hvtx⟩

end FractionalDimension.TannerPhysicalPlacement
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_interior_corner_check