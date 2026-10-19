import FractionalDimension.FaceDiagonalConsistency
import FractionalDimension.PhysicalCheckCenters
import FractionalDimension.SubdivisionFaceAdjacency

/-!
# Actual face incidence maps to the carrier vertex quotient

A source unit edge cannot cross between the two open affine halves. On the
common diagonal the exact nonabelian face charts agree, so the canonical
physical check center is a genuine corner of the placed physical data cell.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

theorem gridAdj_closed_half {L : ℕ} (p q : Grid L)
    (hp : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q) :
    (p.2.val≤p.1.val → q.2.val≤q.1.val) ∧
      (¬p.2.val≤p.1.val → q.1.val≤q.2.val) := by
  simp only [gridAdj,near,Fin.ext_iff] at hpq
  rcases hpq with ⟨h,r⟩ | ⟨r,h⟩ <;> rcases h with h | h <;> omega

/-- A neighboring check can be evaluated in the same closed half-chart as
its mixed-parity data point. The diagonal identity is the only gluing input. -/
theorem keyPoint_adjacent_data_chart (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (f : F) (p q : Grid S.length)
    (hpoint : ∀ x y, x≤S.length → y≤S.length →
      keyPoint S ell a b C (faceKey C S.length f x y)=
      facePoint S ell a b (chosenFace C f x y)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length x y).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length x y).2)
    (hdiag : ∀ t,
      facePoint S ell a b (C.q0 f)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).2 =
      facePoint S ell a b (C.q1 f)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).2)
    (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q) :
    keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)=
      facePoint S ell a b (chosenFace C f p.1.val p.2.val)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val).2 := by
  rw [hpoint _ _ (Nat.le_of_lt_succ q.1.isLt) (Nat.le_of_lt_succ q.2.isLt)]
  have hh := gridAdj_closed_half p q hmix hpq
  by_cases hp : p.2.val≤p.1.val
  · have hq := hh.1 hp
    simp only [chosenFace,hp,hq,↓reduceIte]
  · by_cases hq : q.2.val≤q.1.val
    · have he : q.1.val=q.2.val := Nat.le_antisymm (hh.2 hp) hq
      simp only [chosenFace,hp,hq,↓reduceIte]
      rw [he]
      exact hdiag q.2.val
    · simp only [chosenFace,hp,hq,↓reduceIte]

/-- Canonical actual check centers are incident to the actual placed data
cell for each unit face-grid incidence, once the chart identity is known. -/
theorem face_incident_of_check_chart (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (f : F) (p q : Grid S.length) (hmix : (p.1.val+p.2.val)%2=1)
    (hpq : gridAdj p q)
    (hq : level C S.length (site C S.length (.face f q))≠1)
    (hchart : keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)=
      facePoint S ell a b (chosenFace C f p.1.val p.2.val)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length q.1.val q.2.val).2) :
    CellIncident (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (faceDataSite C S.length
        (by obtain ⟨k,hk⟩ := S.length_odd; omega) f p hmix))
      (checkCenter S ell a b C (site C S.length (.face f q)) hq) := by
  let side := sideOfChecks (C.x f).1 (C.z f).1
  let g := chosenFace C f p.1.val p.2.val
  let aq := affine side S.length q.1.val q.2.val
  let cp := nativeCheckPoint S ell a b C (site C S.length (.face f q)) hq
  have hcx : cp.2.1.val=aq.1/2 := by
    change (keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)).2.1/2=aq.1/2
    exact congrArg (fun r => r.2.1/2) hchart
  have hcy : cp.2.2.val=aq.2/2 := by
    change (keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)).2.2/2=aq.2/2
    exact congrArg (fun r => r.2.2/2) hchart
  have hcg : cp.1=integralCoordinateRouter S ell (a g.2.1) (b g.2.2) aq.1 aq.2 g.1 := by
    change (keyPoint S ell a b C (faceKey C S.length f q.1.val q.2.val)).1=_
    exact congrArg Prod.fst hchart
  rw [qubitPlacement_faceDataSite]
  change CellIncident (integralPrefixEncoding ell S.ratios.length)
    (integralRoutedCell S ell (a g.2.1) (b g.2.2) (affineDataCell side S.length g.1 p hmix))
    (carrierVertexMk (integralPrefixEncoding ell S.ratios.length) cp.1 cp.2.1 cp.2.2)
  refine ⟨cp.2.1,cp.2.2,?_,?_⟩
  · rw [hcx,hcy]
    exact affine_unit_check_corner side S.length g.1 p q hmix hpq
  · apply (carrierVertexMk_eq_iff _ _ _ _ _ _ _).mpr
    refine ⟨rfl,rfl,?_⟩
    rw [hcx,hcy,hcg]
    exact integral_affine_incidence_compatible S ell (a g.2.1) (b g.2.2) g.1 side p q hmix hpq

/-- The actual seed and exact pairing discharge every chart hypothesis. -/
theorem exact_face_incident
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z)
    (p q : Grid S.length) (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q)
    (hq : level (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB)
      S.length (site _ S.length (.face f q))≠1) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    CellIncident (integralPrefixEncoding ell S.ratios.length)
      (qubitPlacement S ell a b C (faceDataSite C S.length
        (by obtain ⟨k,hk⟩ := S.length_odd; omega) f p hmix))
      (checkCenter S ell a b C (site C S.length (.face f q)) hq) := by
  apply face_incident_of_check_chart S ell a b _ f p q hmix hpq hq
  apply keyPoint_adjacent_data_chart S ell a b _ f p q
  · exact fun x y hx hy => exact_keyPoint_face_point S ell a b invI invJ u v r z hA hB f x y hx hy
  · exact fun t => exact_facePoint_diagonal_consistent S ell a b invI invJ u v r z hA hB f t
  · exact hmix
  · exact hpq

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.keyPoint_adjacent_data_chart
#print axioms FractionalDimension.TannerPhysicalPlacement.face_incident_of_check_chart
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_face_incident