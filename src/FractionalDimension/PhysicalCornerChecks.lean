import FractionalDimension.BoundaryCornerChecks
import FractionalDimension.InteriorCornerChecks

/-!
# Every actual physical data qubit has a check at every carrier corner

The actual physical quotient is exhausted by its proved normal forms:
original data, strict X/Z spokes, and strict named square interiors. No
background qubits, padding, corner hypothesis, or graph assumption is used.
-/

namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes
variable {I J U V R ZLoc : Type*}

/-- Full actual carrier-corner coverage of the printed physical subdivision.
The witness is an original physical X or Z row with actual entry one and
canonical center equal to the specified genuine quotient carrier vertex. -/
theorem exact_physical_corner_checks
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    ∀ (q : QSite C S.length)
      (vtx : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)),
      CellIncident (integralPrefixEncoding ell S.ratios.length) (qubitPlacement S ell a b C q) vtx →
      ∃ w : PhysicalCheck C S.length, physicalCheckEntry C S.length w q=1 ∧
        physicalCheckCenter S ell a b C w=vtx := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  have hodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  dsimp only
  intro q vtx hinc
  obtain ⟨normal,hnormal⟩ := qCountSite_surjective C S.length hodd q
  rw [←hnormal] at hinc ⊢
  rcases normal with old | ⟨e,t⟩ | ⟨e,t⟩ | ⟨f,p⟩
  · exact exact_old_corner_check S ell a b invI invJ u v r z hA hB hu hv hr hz hodd old vtx hinc
  · exact exact_xCount_corner_check S ell a b invI invJ u v r z hA hB hr hz hodd e t vtx hinc
  · exact exact_zCount_corner_check S ell a b invI invJ u v r z hA hB hu hv hodd e t vtx hinc
  · let grid := countInteriorGrid p
    have hmix : (grid.1.val+grid.2.val)%2=1 := by
      have h := countInteriorGrid_level p
      change gridLevel grid.1.val grid.2.val=1 at h
      unfold gridLevel at h
      split_ifs at h <;> omega
    have he : qCountSite C S.length hodd (.inr (.inr (.inr (f,p))))=
        faceDataSite C S.length hodd f grid hmix := rfl
    rw [he] at hinc ⊢
    exact exact_interior_corner_check S ell a b invI invJ u v r z hA hB
      f grid (countInteriorGrid_strict p) hmix vtx hinc

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physical_corner_checks