import FractionalDimension.DataFaceRepresentation

/-!
# Exact constraints on actual routed physical fiber representatives

A target carrier cell fixes the affine target coordinates and, for each pair
of occurrence labels i,j, fixes the original group sheet uniquely by the
inverse of the actual coordinate router. These constraints drive uniform
physical-fiber counting without a group-order or subdivision-size factor.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

def cellCenter {H : Type*} {L : ℕ} (c : Cell H L) : ℕ × ℕ :=
  (2*c.x.val+1,2*c.y.val+1)

noncomputable def targetFace (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (target : Cell (IntegralSheet ell S) S.length) (i : I) (j : J) :
    TannerSeed.Face (IntegralSheet ell S) I J :=
  ((integralCoordinateRouter S ell (a i) (b j)
    (cellCenter target).1 (cellCenter target).2).symm target.sheet,i,j)

/-- Actual fiber membership determines both the exact affine coordinate and
the original group sheet; no injectivity of the group labeling is assumed. -/
theorem facePlacement_fiber_constraints (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (hodd : S.length%2=1) (f : F) (p : DataGrid S.length)
    (target : Cell (IntegralSheet ell S) S.length)
    (hplace : qubitPlacement S ell a b C (faceDataMap C S.length hodd (f,p))=target) :
    let oldFace := chosenFace C f p.val.1.val p.val.2.val
    affine (sideOfChecks (C.x f).1 (C.z f).1) S.length p.val.1.val p.val.2.val = cellCenter target ∧
      oldFace = targetFace S ell a b target oldFace.2.1 oldFace.2.2 := by
  let oldFace := chosenFace C f p.val.1.val p.val.2.val
  let side := sideOfChecks (C.x f).1 (C.z f).1
  have hface := qubitPlacement_faceDataSite S ell a b C hodd f p.val p.property
  have hrouted : integralRoutedCell S ell (a oldFace.2.1) (b oldFace.2.2)
      (affineDataCell side S.length oldFace.1 p.val p.property)=target :=
    hface.symm.trans hplace
  have hx := congrArg (fun c : Cell (IntegralSheet ell S) S.length => c.x.val) hrouted
  have hy := congrArg (fun c : Cell (IntegralSheet ell S) S.length => c.y.val) hrouted
  change (affine side S.length p.val.1.val p.val.2.val).1/2=target.x.val at hx
  change (affine side S.length p.val.1.val p.val.2.val).2/2=target.y.val at hy
  have hp1 := p.val.1.isLt
  have hp2 := p.val.2.isLt
  have hparity := affine_mixed_parity side S.length p.val.1.val p.val.2.val
    (by omega) (by omega) p.property
  have hX : (affine side S.length p.val.1.val p.val.2.val).1=2*target.x.val+1 := by omega
  have hY : (affine side S.length p.val.1.val p.val.2.val).2=2*target.y.val+1 := by omega
  have hcoord : affine side S.length p.val.1.val p.val.2.val=cellCenter target := Prod.ext hX hY
  have hsheet := congrArg Cell.sheet hrouted
  change integralCoordinateRouter S ell (a oldFace.2.1) (b oldFace.2.2)
    (2*((affine side S.length p.val.1.val p.val.2.val).1/2)+1)
    (2*((affine side S.length p.val.1.val p.val.2.val).2/2)+1) oldFace.1=target.sheet at hsheet
  rw [hx,hy] at hsheet
  have hg : oldFace.1 = (integralCoordinateRouter S ell (a oldFace.2.1) (b oldFace.2.2)
      (cellCenter target).1 (cellCenter target).2).symm target.sheet := by
    apply (integralCoordinateRouter S ell (a oldFace.2.1) (b oldFace.2.2)
      (cellCenter target).1 (cellCenter target).2).injective
    simpa only [cellCenter,Equiv.apply_symm_apply] using hsheet
  exact ⟨hcoord,Prod.ext hg rfl⟩

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.facePlacement_fiber_constraints