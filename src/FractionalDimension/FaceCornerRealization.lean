import FractionalDimension.PhysicalSupportPlacement

/-!
# Face neighbors realize the specified actual carrier corner

The canonical check coordinates come from the original affine map. Combined
with actual support placement, their quotient class is precisely the chosen
corner class of the actual placed data cell, not merely some incident vertex.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

theorem nativeCheckPoint_face_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (f : F) (q : Grid S.length)
    (hq : level C S.length (site C S.length (.face f q))≠1)
    (X Y : Fin (S.length+1))
    (hcoord : affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val=
      (2*X.val,2*Y.val)) :
    (nativeCheckPoint S ell a b C (site C S.length (.face f q)) hq).2=(X,Y) := by
  have hcoords := keyPoint_face_coordinates S ell a b C f q.1.val q.2.val
    (Nat.le_of_lt_succ q.1.isLt) (Nat.le_of_lt_succ q.2.isLt)
  apply Prod.ext <;> apply Fin.ext
  · change (keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)).2.1/2=X.val
    rw [hcoords,hcoord]
    omega
  · change (keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)).2.2/2=Y.val
    rw [hcoords,hcoord]
    omega

/-- A check already incident to the placed cell is the exact specified corner
when its true affine coordinates are the doubled corner coordinates. -/
theorem checkCenter_eq_corner_of_incident (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (c : Cell (IntegralSheet ell S) S.length) (f : F) (q : Grid S.length)
    (hq : level C S.length (site C S.length (.face f q))≠1)
    (X Y : Fin (S.length+1))
    (hcoord : affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val=
      (2*X.val,2*Y.val))
    (hinc : CellIncident (integralPrefixEncoding ell S.ratios.length) c
      (checkCenter S ell a b C (site C S.length (.face f q)) hq)) :
    checkCenter S ell a b C (site C S.length (.face f q)) hq=
      carrierVertexMk (integralPrefixEncoding ell S.ratios.length) c.sheet X Y := by
  let cp := nativeCheckPoint S ell a b C (site C S.length (.face f q)) hq
  have hcp : cp.2=(X,Y) := nativeCheckPoint_face_coordinates S ell a b C f q hq X Y hcoord
  have hcx : cp.2.1=X := congrArg Prod.fst hcp
  have hcy : cp.2.2=Y := congrArg Prod.snd hcp
  obtain ⟨X',Y',_,heq⟩ := hinc
  change carrierVertexMk (integralPrefixEncoding ell S.ratios.length) c.sheet X' Y'=
    carrierVertexMk (integralPrefixEncoding ell S.ratios.length) cp.1 cp.2.1 cp.2.2 at heq
  rw [hcx,hcy] at heq
  obtain ⟨hx,hy,_⟩ := (carrierVertexMk_eq_iff _ _ _ _ _ _ _).mp heq
  subst X'
  subst Y'
  change carrierVertexMk (integralPrefixEncoding ell S.ratios.length) cp.1 cp.2.1 cp.2.2=_
  rw [hcx,hcy]
  exact heq.symm

/-- Exact original paired-face neighbors realize the precise placed-cell
corner, with no incidence or chart hypothesis left over. -/
theorem exact_face_checkCenter_eq_corner
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z)
    (p q : Grid S.length) (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q)
    (hq : level (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB)
      S.length (site _ S.length (.face f q))≠1)
    (X Y : Fin (S.length+1))
    (hcoord : affine (sideOfChecks
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).x f).1
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).z f).1)
        S.length q.1.val q.2.val=(2*X.val,2*Y.val)) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    checkCenter S ell a b C (site C S.length (.face f q)) hq=
      carrierVertexMk (integralPrefixEncoding ell S.ratios.length)
        (qubitPlacement S ell a b C (faceDataSite C S.length
          (by obtain ⟨k,hk⟩ := S.length_odd; omega) f p hmix)).sheet X Y := by
  apply checkCenter_eq_corner_of_incident S ell a b _ _ f q hq X Y hcoord
  exact exact_face_incident S ell a b invI invJ u v r z hA hB f p q hmix hpq hq

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.nativeCheckPoint_face_coordinates
#print axioms FractionalDimension.TannerPhysicalPlacement.checkCenter_eq_corner_of_incident
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_face_checkCenter_eq_corner