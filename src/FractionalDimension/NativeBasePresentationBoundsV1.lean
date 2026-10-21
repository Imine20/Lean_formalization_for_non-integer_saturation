import FractionalDimension.NativePhysicalOccurrenceBoundsV1
import FractionalDimension.SubdivisionStarGraph

set_option backward.isDefEq.respectTransparency false

/-! SOURCE_NOT_COMPILED. Exact finite relabeling to the manuscript's native BASE P.
No Pauli-value deduplication, row replacement or altered Star completion is used.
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
local notation "HC" => TannerSubdivision.exact_physical_matrices_commute a b invI invJ u v r z hOrthA hOrthB
  S.length (SubdivisionStarGraph.length_mod_two S)
local notation "Label" => FiniteCSS.namedGeneratorLabel (HXsub C0 S.length) (HZsub C0 S.length) HC

/-- Every original actual X/Z row, indexed through the original finite equivalence. -/
def nativeBasePresentation :=
  FiniteCSS.namedPresentation (HXsub C0 S.length) (HZsub C0 S.length) HC

def nativeBaseCenter
    (i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount) :
    CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length) :=
  physicalCheckCenter S ell a b C0 (Label i)

/-- The existing manuscript Star is literally the completion of this BASE and center map. -/
theorem actual_starPresentation_eq_base_completion :
    SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hOrthA hOrthB =
      (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).starCompletion
        (nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB) := rfl

/-- The real BASE center-fiber A, with no externally supplied count premise. -/
theorem nativeBase_center_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (target : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    Nat.card {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB i = target} ≤
      nativeCenterMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell := by
  classical
  let T := finiteFiber (physicalCheckCenter S ell a b C0) target
  let e : {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB i = target} ≃ T := {
    toFun := fun i => ⟨Label i.val, (mem_finiteFiber _ _ _).mpr i.property⟩
    invFun := fun w => ⟨(Label).symm w.val, by
      have hw := (mem_finiteFiber _ _ _).mp w.property
      simpa only [nativeBaseCenter, Equiv.apply_symm_apply] using hw⟩
    left_inv := by intro i; apply Subtype.ext; exact (Label).symm_apply_apply i.val
    right_inv := by intro w; apply Subtype.ext; exact (Label).apply_symm_apply w.val }
  have hc : Nat.card {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nativeBaseCenter S ell a b invI invJ u v r z hOrthA hOrthB i = target} = T.card := by
    calc
      _ = Nat.card T := Nat.card_congr e
      _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hc.le.trans (physicalCheckCenter_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz target)

/-- The real BASE qubit-occurrence B=4A, not the deduplicated Q participation. -/
theorem nativeBase_occurrence_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (q : Fin (Fintype.card (QSite C0 S.length))) :
    Nat.card {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nonidentityAt ((nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generator i) q} ≤
      nativeBaseOccurrenceBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) ell := by
  classical
  let q0 := (Fintype.equivFin (QSite C0 S.length)).symm q
  let T := Finset.univ.filter (fun w : PhysicalCheck C0 S.length => physicalCheckEntry C0 S.length w q0 = 1)
  have hiff (i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount) :
      nonidentityAt ((nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generator i) q ↔
      physicalCheckEntry C0 S.length (Label i) q0 = 1 := by
    change nonidentityAt ((FiniteCSS.namedPresentation (HXsub C0 S.length) (HZsub C0 S.length) HC).generator i) q ↔ _
    rw [FiniteCSS.namedPresentation_nonidentity_iff]
    cases hl : Label i <;> simp only [q0, hl, physicalCheckEntry, f2_ne_zero_iff_eq_one]
  let e : {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nonidentityAt ((nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generator i) q} ≃ T := {
    toFun := fun i => ⟨Label i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff i.val).mp i.property⟩⟩
    invFun := fun w => ⟨(Label).symm w.val, (hiff _).mpr (by
      simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp w.property).2)⟩
    left_inv := by intro i; apply Subtype.ext; exact (Label).symm_apply_apply i.val
    right_inv := by intro w; apply Subtype.ext; exact (Label).apply_symm_apply w.val }
  have hc : Nat.card {i : Fin (nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generatorCount //
      nonidentityAt ((nativeBasePresentation S ell a b invI invJ u v r z hOrthA hOrthB).generator i) q} = T.card := by
    calc
      _ = Nat.card T := Nat.card_congr e
      _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hc.le.trans (physical_active_occurrences_uniform S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz q0)

end
end FractionalDimension.NativeCarrierCenterFibersV1
