import FractionalDimension.NativeRawStarOccurrenceV1

/-! SOURCE_NOT_COMPILED. Literal clients for all twenty-five local proof exports.
No named axiom report is yet executed or accepted.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1.Expected
open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open scoped BigOperators
noncomputable section

example {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (hb : 0 < b)
    (h : H) (X Y : Fin (js.prod + 1)) :
    (finiteFiber (fun g => carrierVertexMk encode g X Y) (carrierVertexMk encode h X Y)).card ≤ b ^ 2 :=
  sheet_class_fiber_card_le js encode hb h X Y

example {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (hb : 0 < b) (v : CarrierVertex js encode) :
    (finiteFiber (rawVertexClass encode) v).card ≤ b ^ 2 := raw_vertex_fiber_card_le js encode hb v

example (S : SubdivisionData) (ell : ℕ)
    (v : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    (finiteFiber (rawVertexClass (integralPrefixEncoding ell S.ratios.length)) v).card ≤
      CongruenceDigits.branching ell ^ 2 := integral_raw_vertex_fiber_card_le S ell v

example {D H : Type*} [Fintype D] [Fintype H] {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (hb : 0 < b) (point : D → RawCarrierVertex H js.prod)
    (K : ℕ) (hK : ∀ p, (finiteFiber point p).card ≤ K) (v : CarrierVertex js encode) :
    (finiteFiber (fun d => rawVertexClass encode (point d)) v).card ≤ b ^ 2 * K :=
  point_fiber_to_quotient_fiber js encode hb point K hK v

example {H : Type*} {b : ℕ} {js : List ℕ} (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    (cellCornerVertices encode c).card ≤ 4 := cellCornerVertices_card_le_four encode c

example {H : Type*} {b : ℕ} {js : List ℕ} (encode : H ≃ DigitWord b js.length)
    (c : Cell H js.prod) (w : CarrierVertex js encode) (hw : CellIncident encode c w) :
    w ∈ cellCornerVertices encode c := cellIncident_mem_cellCornerVertices encode c w hw

example {D H : Type*} [Fintype D] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (center : D → CarrierVertex js encode)
    (c : Cell H js.prod) (T : Finset D) (A : ℕ)
    (hA : ∀ w, (finiteFiber center w).card ≤ A) (hs : ∀ i ∈ T, CellIncident encode c (center i)) :
    T.card ≤ 4 * A := occurrence_card_le_four_mul_center_fiber encode center c T A hA hs

example {X Q Z F : Type*} (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (physicalCheckSite C L) := physicalCheckSite_injective C L

example {X Q Z F : Type*} (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (he : FaceEdgeCovered C) (w : PhysicalCheck C L) :
    (∃ x : X, physicalCheckSite C L w = site C L (.oldX x)) ∨
    (∃ z : Z, physicalCheckSite C L w = site C L (.oldZ z)) ∨
    (∃ f : F, ∃ p : Grid L, physicalCheckSite C L w = site C L (.face f p)) :=
  physicalCheck_old_or_face C L hodd he w

example {H T : Type*} [Fintype H] [Fintype T] (f : (Bool × H × T) → H × ℕ × ℕ)
    (hfirst : ∀ x, (f x).1 = x.2.1) (target : H × ℕ × ℕ) :
    (finiteFiber f target).card ≤ 2 * Fintype.card T := bool_sheet_tag_fiber_card_le f hfirst target

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
  (invI : I ≃ I) (invJ : J ≃ J)
  (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
  (hOrthA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
  (hOrthB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
  (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)

local notation "C0" => TannerSubdivision.exactSquares a b invI invJ u v r z hOrthA hOrthB
local notation "K0" => 2 * Fintype.card U * Fintype.card V + 2 * Fintype.card R * Fintype.card ZLoc +
  8 * Fintype.card U * Fintype.card V * Fintype.card R * Fintype.card ZLoc * Fintype.card I * Fintype.card J
local notation "A0" => CongruenceDigits.branching ell ^ 2 * K0
local notation "B0" => 4 * A0
local notation "P0" => nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB
local notation "center0" => nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB
local notation "Star0" => SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hOrthA hOrthB

example (w : PhysicalCheck C0 S.length) :
    rawVertexClass (integralPrefixEncoding ell S.ratios.length) (physicalNativeCheckPoint S ell a b C0 w) =
      physicalCheckCenter S ell a b C0 w := physicalNativeCheckPoint_class S ell a b C0 w

example (A : ℕ) (hc : ∀ w, (finiteFiber (physicalCheckCenter S ell a b C0) w).card ≤ A)
    (q : QSite C0 S.length) :
    (Finset.univ.filter (fun w : PhysicalCheck C0 S.length => physicalCheckEntry C0 S.length w q = 1)).card ≤ 4 * A :=
  physical_active_occurrences_le_four_mul S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz A hc q

example (f : TannerSubdivision.SquareID a b invI invJ u v r z) (p : Grid S.length)
    (target : IntegralSheet ell S × ℕ × ℕ)
    (hp : faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB (f,p) = target) :
    let old := chosenFace C0 f p.1.val p.2.val
    affine (sideOfChecks ((C0).x f).1 ((C0).z f).1) S.length p.1.val p.2.val = target.2 ∧
      old = checkTargetFace S ell a b target old.2.1 old.2.2 :=
  faceChartPoint_fiber_constraints S ell a b invI invJ u v r z hOrthA hOrthB f p target hp

example (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB) target).card ≤
      8 * Fintype.card U * Fintype.card V * Fintype.card R * Fintype.card ZLoc * Fintype.card I * Fintype.card J :=
  faceChartPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target

example (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (fun x : Bool × IntegralSheet ell S × U × V => keyPoint S ell a b C0 (.oldX x)) target).card ≤
      2 * Fintype.card U * Fintype.card V := oldX_point_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target

example (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (fun x : Bool × IntegralSheet ell S × R × ZLoc => keyPoint S ell a b C0 (.oldZ x)) target).card ≤
      2 * Fintype.card R * Fintype.card ZLoc := oldZ_point_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target

example (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (physicalCheckRawPoint S ell a b invI invJ u v r z hOrthA hOrthB) target).card ≤ K0 :=
  physicalCheckRawPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz target

example (w : Site C0 S.length) (hw : level C0 S.length w ≠ 1) :
    keyPoint S ell a b C0 (siteKey C0 S.length w) =
      ((nativeCheckPoint S ell a b C0 w hw).1, 2 * (nativeCheckPoint S ell a b C0 w hw).2.1.val,
        2 * (nativeCheckPoint S ell a b C0 w hw).2.2.val) := nativeCheckPoint_double S ell a b C0 w hw

example (target : RawCarrierVertex (IntegralSheet ell S) S.length) :
    (finiteFiber (physicalNativeCheckPoint S ell a b C0) target).card ≤ K0 :=
  physicalNativeCheckPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz target

example (target : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    (finiteFiber (physicalCheckCenter S ell a b C0) target).card ≤ A0 :=
  physicalCheckCenter_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz target

example (q : QSite C0 S.length) :
    (Finset.univ.filter (fun w : PhysicalCheck C0 S.length => physicalCheckEntry C0 S.length w q = 1)).card ≤ B0 :=
  physical_active_occurrences_uniform S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz q

example : Star0 = (P0).starCompletion center0 := actual_starPresentation_eq_base_completion S ell a b invI invJ u v r z hOrthA hOrthB

example (target : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    Nat.card {i : Fin (P0).generatorCount // center0 i = target} ≤ A0 :=
  nativeBase_center_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz target

example (q : Fin (Fintype.card (QSite C0 S.length))) :
    Nat.card {i : Fin (P0).generatorCount // nonidentityAt ((P0).generator i) q} ≤ B0 :=
  nativeBase_occurrence_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz q

example (q : Fin (Fintype.card (QSite C0 S.length))) :
    Nat.card {j : Fin (Star0).generatorCount // nonidentityAt ((Star0).generator j) q} ≤ B0 + 2 * A0 * B0 :=
  nativeStar_occurrence_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz q

#print axioms FractionalDimension.NativeCarrierCenterFibersV1.sheet_class_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.raw_vertex_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.integral_raw_vertex_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.point_fiber_to_quotient_fiber
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalNativeCheckPoint_class
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.cellCornerVertices_card_le_four
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.cellIncident_mem_cellCornerVertices
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.occurrence_card_le_four_mul_center_fiber
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physical_active_occurrences_le_four_mul
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.faceChartPoint_fiber_constraints
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.faceChartPoint_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalCheckSite_injective
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalCheck_old_or_face
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.bool_sheet_tag_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.oldX_point_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.oldZ_point_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalCheckRawPoint_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.nativeCheckPoint_double
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalNativeCheckPoint_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physicalCheckCenter_fiber_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.physical_active_occurrences_uniform
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.actual_starPresentation_eq_base_completion
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.nativeBase_center_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.nativeBase_occurrence_card_le
#print axioms FractionalDimension.NativeCarrierCenterFibersV1.nativeStar_occurrence_card_le

end
end FractionalDimension.NativeCarrierCenterFibersV1.Expected
