import FractionalDimension.NativeLocalCheckMultiplicityV1

/-! SOURCE_NOT_COMPILED. Actual uniform native center and row-occurrence bounds.
All local geometry and count premises are derived; no requested A/B certificate is input.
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

/-- Before every subdivision and sheet label, A depends only on fixed local types and ell. -/
def nativeCenterMultiplicity (ell : ℕ) : ℕ := CongruenceDigits.branching ell ^ 2 *
  nativeLocalCheckMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc)

def nativeBaseOccurrenceBound (ell : ℕ) : ℕ := 4 *
  nativeCenterMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell

/-- Uniform A on the actual physical check CENTER map. Every old and face occurrence counts. -/
theorem physicalCheckCenter_fiber_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (target : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    (finiteFiber (physicalCheckCenter S ell a b C0) target).card ≤
      nativeCenterMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell := by
  have hb : 0 < CongruenceDigits.branching ell := by
    unfold CongruenceDigits.branching
    positivity
  have h := point_fiber_to_quotient_fiber S.ratios (integralPrefixEncoding ell S.ratios.length) hb
    (physicalNativeCheckPoint S ell a b C0)
    (nativeLocalCheckMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc))
    (physicalNativeCheckPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz)
    target
  simpa only [physicalNativeCheckPoint_class, nativeCenterMultiplicity] using h

/-- Uniform B=4A on actual original row occurrences, without a center-fiber premise. -/
theorem physical_active_occurrences_uniform
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (q : QSite C0 S.length) :
    (Finset.univ.filter (fun w : PhysicalCheck C0 S.length =>
      physicalCheckEntry C0 S.length w q = 1)).card ≤
        nativeBaseOccurrenceBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell := by
  exact physical_active_occurrences_le_four_mul S ell a b invI invJ u v r z hOrthA hOrthB
    hu hv hr hz (nativeCenterMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell)
    (physicalCheckCenter_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz) q

end
end FractionalDimension.NativeCarrierCenterFibersV1
