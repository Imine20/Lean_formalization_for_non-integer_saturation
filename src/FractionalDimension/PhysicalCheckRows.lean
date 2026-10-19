import FractionalDimension.FaceCornerRealization

/-! The combined row type retains every actual physical X and Z check. -/
namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes
variable {I J U V R ZLoc F X Q Z : Type*}

abbrev PhysicalCheck (C : TannerSquares X Q Z F) (L : ℕ) := XSite C L ⊕ ZSite C L

noncomputable def physicalCheckEntry (C : TannerSquares X Q Z F) (L : ℕ)
    (w : PhysicalCheck C L) (q : QSite C L) : F2 :=
  match w with | .inl x => HXsub C L x q | .inr z => HZsub C L z q

noncomputable def physicalCheckCenter (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (w : PhysicalCheck C S.length) :
    CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length) :=
  match w with
  | .inl x => xCheckCenter S ell a b C x
  | .inr z => zCheckCenter S ell a b C z

/-- The actual combined X/Z row list has support only at its genuine carrier
check center. This consumes derived local full support, not geometry inputs. -/
theorem exact_physicalCheck_support
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (w : PhysicalCheck C S.length) (q : QSite C S.length),
      physicalCheckEntry C S.length w q=1 →
      CellIncident (integralPrefixEncoding ell S.ratios.length)
        (qubitPlacement S ell a b C q) (physicalCheckCenter S ell a b C w) := by
  dsimp only
  intro w q hw
  cases w with
  | inl x => exact exact_X_support_placement S ell a b invI invJ u v r z hA hB hu hv hr hz x q hw
  | inr y => exact exact_Z_support_placement S ell a b invI invJ u v r z hA hB hu hv hr hz y q hw

/-- A true affine neighboring check realizes the requested actual quotient
corner and is an actual row with entry one on the physical data qubit. -/
theorem exact_face_corner_check
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z)
    (p qc : Grid S.length) (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p qc)
    (X Y : Fin (S.length+1))
    (hcoord : affine (sideOfChecks
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).x f).1
        ((TannerSubdivision.exactSquares a b invI invJ u v r z hA hB).z f).1)
        S.length qc.1.val qc.2.val=(2*X.val,2*Y.val)) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    let q := faceDataSite C S.length (by obtain ⟨k,hk⟩ := S.length_odd; omega) f p hmix
    ∃ w : PhysicalCheck C S.length, physicalCheckEntry C S.length w q=1 ∧
      physicalCheckCenter S ell a b C w=
        carrierVertexMk (integralPrefixEncoding ell S.ratios.length)
          (qubitPlacement S ell a b C q).sheet X Y := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  have hLodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  let q := faceDataSite C S.length hLodd f p hmix
  dsimp only
  have heven := gridAdj_other_parity p qc hmix hpq
  have hlevels : gridLevel qc.1.val qc.2.val=0 ∨ gridLevel qc.1.val qc.2.val=2 := by
    unfold gridLevel
    split_ifs <;> omega
  have hreverse : gridAdj qc p := by
    simpa only [gridAdj,near,eq_comm,or_comm] using hpq
  rcases hlevels with hx | hz
  · let x : XSite C S.length :=
      ⟨site C S.length (.face f qc),(level_face_site C S.length hLodd f qc).trans hx⟩
    refine ⟨.inl x,?_,?_⟩
    · exact face_X_incidence C S.length hLodd f p qc hmix hx hreverse
    · exact exact_face_checkCenter_eq_corner S ell a b invI invJ u v r z hA hB f p qc hmix hpq
        (by change level C S.length (site C S.length (.face f qc))≠1
            rw [level_face_site C S.length hLodd f qc,hx]; decide) X Y hcoord
  · let y : ZSite C S.length :=
      ⟨site C S.length (.face f qc),(level_face_site C S.length hLodd f qc).trans hz⟩
    refine ⟨.inr y,?_,?_⟩
    · exact face_Z_incidence C S.length hLodd f p qc hmix hz hreverse
    · exact exact_face_checkCenter_eq_corner S ell a b invI invJ u v r z hA hB f p qc hmix hpq
        (by change level C S.length (site C S.length (.face f qc))≠1
            rw [level_face_site C S.length hLodd f qc,hz]; decide) X Y hcoord

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physicalCheck_support
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_face_corner_check