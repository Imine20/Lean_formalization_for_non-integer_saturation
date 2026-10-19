import FractionalDimension.NativePhysicalCheckCoverageV1

/-! SOURCE_NOT_COMPILED. Uniform LOCAL multiplicity of actual native check points.
All original rows, including zero old rows, are counted as occurrences.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open scoped BigOperators
noncomputable section

/-- Once the real group sheet is fixed, a Bool/local tag counts every old occurrence. -/
theorem bool_sheet_tag_fiber_card_le {H T : Type*} [Fintype H] [Fintype T]
    (f : (Bool × H × T) → H × ℕ × ℕ)
    (hfirst : ∀ x, (f x).1 = x.2.1) (target : H × ℕ × ℕ) :
    (finiteFiber f target).card ≤ 2 * Fintype.card T := by
  classical
  let P := finiteFiber f target
  let tag : P → Bool × T := fun p => (p.val.1, p.val.2.2)
  have hinj : Function.Injective tag := by
    intro p q he
    have hp : p.val.2.1 = target.1 :=
      (hfirst p.val).symm.trans (congrArg Prod.fst ((mem_finiteFiber _ _ _).mp p.property))
    have hq : q.val.2.1 = target.1 :=
      (hfirst q.val).symm.trans (congrArg Prod.fst ((mem_finiteFiber _ _ _).mp q.property))
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : Bool × T => x.1) he)
      (Prod.ext (hp.trans hq.symm) (congrArg (fun x : Bool × T => x.2) he))
  have hc := Fintype.card_le_of_injective tag hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] using hc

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

/-- Raw check-point coordinates prior to dividing the even coordinates by two. -/
def physicalCheckRawPoint (w : PhysicalCheck C0 S.length) : IntegralSheet ell S × ℕ × ℕ :=
  keyPoint S ell a b C0 (siteKey C0 S.length (physicalCheckSite C0 S.length w))

/-- This constant has no group-order, subdivision-length or family-index factor. -/
def nativeLocalCheckMultiplicity : ℕ :=
  2 * Fintype.card U * Fintype.card V + 2 * Fintype.card R * Fintype.card ZLoc +
    8 * Fintype.card U * Fintype.card V * Fintype.card R * Fintype.card ZLoc *
      Fintype.card I * Fintype.card J

/-- The genuine old-X rows can be zero; they are still counted exactly as indexed. -/
theorem oldX_point_fiber_card_le (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (fun x : Bool × IntegralSheet ell S × U × V =>
      keyPoint S ell a b C0 (.oldX x)) target).card ≤ 2 * Fintype.card U * Fintype.card V := by
  have h := bool_sheet_tag_fiber_card_le
    (fun x : Bool × IntegralSheet ell S × U × V => keyPoint S ell a b C0 (.oldX x))
    (by rintro ⟨s,g,t⟩; cases s <;> rfl) target
  simpa only [Fintype.card_prod, Nat.mul_assoc] using h

theorem oldZ_point_fiber_card_le (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (fun x : Bool × IntegralSheet ell S × R × ZLoc =>
      keyPoint S ell a b C0 (.oldZ x)) target).card ≤ 2 * Fintype.card R * Fintype.card ZLoc := by
  have h := bool_sheet_tag_fiber_card_le
    (fun x : Bool × IntegralSheet ell S × R × ZLoc => keyPoint S ell a b C0 (.oldZ x))
    (by rintro ⟨s,g,t⟩; cases s <;> rfl) target
  simpa only [Fintype.card_prod, Nat.mul_assoc] using h

/-- Actual normal forms, exact pairing edge coverage, old-tag counts and all-parity
face fibers discharge the entire local multiplicity, without an input bound. -/
theorem physicalCheckRawPoint_fiber_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (physicalCheckRawPoint S ell a b invI invJ u v r z hOrthA hOrthB) target).card ≤
      nativeLocalCheckMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) := by
  classical
  let P := finiteFiber (physicalCheckRawPoint S ell a b invI invJ u v r z hOrthA hOrthB) target
  let Xf := finiteFiber (fun x : Bool × IntegralSheet ell S × U × V => keyPoint S ell a b C0 (.oldX x)) target
  let Zf := finiteFiber (fun x : Bool × IntegralSheet ell S × R × ZLoc => keyPoint S ell a b C0 (.oldZ x)) target
  let Ff := finiteFiber (faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB) target
  let Xs := Xf.image (fun x => site C0 S.length (.oldX x))
  let Zs := Zf.image (fun x => site C0 S.length (.oldZ x))
  let Fs := Ff.image (fun fp => site C0 S.length (.face fp.1 fp.2))
  have hodd : S.length % 2 = 1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hEdge := TannerSubdivision.exactSquares_faceEdgeCovered a b invI invJ u v r z hOrthA hOrthB hu hv hr hz
  have hsub : P.image (physicalCheckSite C0 S.length) ⊆ Xs ∪ Zs ∪ Fs := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    have hp := (mem_finiteFiber _ _ _).mp hq
    change keyPoint S ell a b C0 (siteKey C0 S.length (physicalCheckSite C0 S.length q)) = target at hp
    rcases physicalCheck_old_or_face C0 S.length hodd hEdge q with ⟨x,hx⟩ | ⟨z,hz⟩ | ⟨f,p,hf⟩
    · rw [hx, siteKey_site] at hp
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨x, (mem_finiteFiber _ _ _).mpr hp, hx.symm⟩
    · rw [hz, siteKey_site] at hp
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z, (mem_finiteFiber _ _ _).mpr hp, hz.symm⟩
    · rw [hf, siteKey_site] at hp
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(f,p), (mem_finiteFiber _ _ _).mpr hp, hf.symm⟩
  have himage : (P.image (physicalCheckSite C0 S.length)).card = P.card :=
    Finset.card_image_of_injective P (physicalCheckSite_injective C0 S.length)
  have hsubcard := Finset.card_le_card hsub
  have hunion1 := Finset.card_union_le Xs Zs
  have hunion2 := Finset.card_union_le (Xs ∪ Zs) Fs
  have hXi : Xs.card ≤ Xf.card := Finset.card_image_le
  have hZi : Zs.card ≤ Zf.card := Finset.card_image_le
  have hFi : Fs.card ≤ Ff.card := Finset.card_image_le
  have hX := oldX_point_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target
  have hZ := oldZ_point_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target
  have hF := faceChartPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB target
  change P.card ≤ _
  change Xf.card ≤ _ at hX
  change Zf.card ≤ _ at hZ
  change Ff.card ≤ _ at hF
  dsimp only [nativeLocalCheckMultiplicity]
  omega

/-- Even canonical check coordinates are recovered exactly from the native point. -/
theorem nativeCheckPoint_double {F : Type*}
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (w : Site C S.length) (hw : level C S.length w ≠ 1) :
    keyPoint S ell a b C (siteKey C S.length w) =
      ((nativeCheckPoint S ell a b C w hw).1,
        2 * (nativeCheckPoint S ell a b C w hw).2.1.val,
        2 * (nativeCheckPoint S ell a b C w hw).2.2.val) := by
  have hb := site_check_point_bounds S ell a b C w hw
  rcases hb with ⟨hx,hy,_,_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (keyPoint S ell a b C (siteKey C S.length w)).2.1 =
        2 * ((keyPoint S ell a b C (siteKey C S.length w)).2.1 / 2)
      omega
    · change (keyPoint S ell a b C (siteKey C S.length w)).2.2 =
        2 * ((keyPoint S ell a b C (siteKey C S.length w)).2.2 / 2)
      omega

/-- The actual local bound on complete physical-check occurrences before quotienting. -/
theorem physicalNativeCheckPoint_fiber_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (target : RawCarrierVertex (IntegralSheet ell S) S.length) :
    (finiteFiber (physicalNativeCheckPoint S ell a b C0) target).card ≤
      nativeLocalCheckMultiplicity (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) := by
  classical
  let doubleTarget := (target.1, 2 * target.2.1.val, 2 * target.2.2.val)
  have hdouble (w : PhysicalCheck C0 S.length) :
      physicalCheckRawPoint S ell a b invI invJ u v r z hOrthA hOrthB w =
        ((physicalNativeCheckPoint S ell a b C0 w).1,
          2 * (physicalNativeCheckPoint S ell a b C0 w).2.1.val,
          2 * (physicalNativeCheckPoint S ell a b C0 w).2.2.val) := by
    rcases w with x | z
    · exact nativeCheckPoint_double S ell a b C0 x.val (by have := x.property; omega)
    · exact nativeCheckPoint_double S ell a b C0 z.val (by have := z.property; omega)
  have hsub : finiteFiber (physicalNativeCheckPoint S ell a b C0) target ⊆
      finiteFiber (physicalCheckRawPoint S ell a b invI invJ u v r z hOrthA hOrthB) doubleTarget := by
    intro w hw
    apply (mem_finiteFiber _ _ _).mpr
    have he := (mem_finiteFiber _ _ _).mp hw
    simpa only [he, doubleTarget] using hdouble w
  exact (Finset.card_le_card hsub).trans
    (physicalCheckRawPoint_fiber_card_le S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz doubleTarget)

end
end FractionalDimension.NativeCarrierCenterFibersV1
