import FractionalDimension.FaceIncidencePlacement

/-!
# Global support placement for the original physical subdivision

Every actual deduplicated X/Z matrix incidence maps to a common genuine
carrier corner. Named-edge coverage follows from the actual local support
rows and exact pairing, rather than being a new geometric assumption.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes

variable {I J U V R ZLoc : Type*}

/-- Global actual adjacency follows from exact face incidence and the proved
coverage of all original X-Q and Z-Q incidence edges. -/
theorem exact_unitAdj_incident
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (q : QSite C S.length) (w : Site C S.length) (hw : level C S.length w≠1),
      UnitAdj C S.length w q.val →
      CellIncident (integralPrefixEncoding ell S.ratios.length)
        (qubitPlacement S ell a b C q) (checkCenter S ell a b C w hw) := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  dsimp only
  intro q w hw hadj
  have hLodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hcov : FaceEdgeCovered C :=
    TannerSubdivision.exactSquares_faceEdgeCovered a b invI invJ u v r z hA hB hu hv hr hz
  obtain ⟨f,pc,pd,hpc,hpd,hgrid⟩ :=
    unitAdj_face_representatives C S.length S.length_pos hcov w q.val hadj
  have hdata : gridLevel pd.1.val pd.2.val=1 := by
    have hp := congrArg (level C S.length) hpd
    rw [level_face_site C S.length hLodd] at hp
    exact hp.trans q.property
  have hmix : (pd.1.val+pd.2.val)%2=1 := by
    unfold gridLevel at hdata
    split_ifs at hdata <;> omega
  have hfaceData : faceDataSite C S.length hLodd f pd hmix=q := Subtype.ext hpd
  have hcheck : level C S.length (site C S.length (.face f pc))≠1 := by
    rw [hpc]
    exact hw
  have hcenter : checkCenter S ell a b C (site C S.length (.face f pc)) hcheck=
      checkCenter S ell a b C w hw := by
    cases hpc
    rfl
  have hreverse : gridAdj pd pc := by
    simpa only [gridAdj,near,eq_comm,or_comm] using hgrid
  have hlocal := exact_face_incident S ell a b invI invJ u v r z hA hB
    f pd pc hmix hreverse hcheck
  change CellIncident (integralPrefixEncoding ell S.ratios.length)
    (qubitPlacement S ell a b C (faceDataSite C S.length hLodd f pd hmix))
    (checkCenter S ell a b C (site C S.length (.face f pc)) hcheck) at hlocal
  rw [hfaceData,hcenter] at hlocal
  exact hlocal

/-- Every nonzero actual subdivided X-check entry has the printed carrier
check center as a genuine corner of its placed physical data cell. -/
theorem exact_X_support_placement
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (x : XSite C S.length) (q : QSite C S.length), HXsub C S.length x q=1 →
      CellIncident (integralPrefixEncoding ell S.ratios.length)
        (qubitPlacement S ell a b C q) (xCheckCenter S ell a b C x) := by
  dsimp only
  intro x q hx
  apply exact_unitAdj_incident S ell a b invI invJ u v r z hA hB hu hv hr hz q x.val
  exact (HXsub_eq_one_iff _ _ _ _).mp hx

/-- The same statement holds for every actual subdivided Z-check entry. -/
theorem exact_Z_support_placement
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (y : ZSite C S.length) (q : QSite C S.length), HZsub C S.length y q=1 →
      CellIncident (integralPrefixEncoding ell S.ratios.length)
        (qubitPlacement S ell a b C q) (zCheckCenter S ell a b C y) := by
  dsimp only
  intro y q hy
  apply exact_unitAdj_incident S ell a b invI invJ u v r z hA hB hu hv hr hz q y.val
  exact (HZsub_eq_one_iff _ _ _ _).mp hy

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.exact_unitAdj_incident
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_X_support_placement
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_Z_support_placement