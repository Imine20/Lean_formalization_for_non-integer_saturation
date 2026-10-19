import FractionalDimension.NativeBasePresentationBoundsV1
import FractionalDimension.StarOccurrence

/-! SOURCE_NOT_COMPILED. Raw append-all-pairs participation on the original physical Star.
The fixed A/B constants are derived internally from local row types and genuine branching.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open scoped BigOperators
noncomputable section

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
  (invI : I ≃ I) (invJ : J ≃ J)
  (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
  (hOrthA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
  (hOrthB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)

local notation "C0" => TannerSubdivision.exactSquares a b invI invJ u v r z hOrthA hOrthB
local notation "A0" => nativeCenterMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell
local notation "B0" => nativeBaseOccurrenceBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell

/-- This is the raw native Star P, with duplicate Pauli values retained as separate indices. -/
theorem nativeStar_occurrence_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (q : Fin (Fintype.card (QSite C0 S.length))) :
    Nat.card {j : Fin (SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nonidentityAt ((SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hOrthA hOrthB).generator j) q} ≤
        B0 + 2 * A0 * B0 := by
  rw [actual_starPresentation_eq_base_completion]
  exact GeneratingPresentation.starCompletion_occurrence_card_le
    (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB)
    (nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB) A0 B0
    (nativeBase_center_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz)
    (nativeBase_occurrence_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz) q

end
end FractionalDimension.NativeCarrierCenterFibersV1
