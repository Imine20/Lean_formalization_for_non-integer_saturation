import FractionalDimension.NativeBaseIncidenceReductionV1

/-! SOURCE_NOT_COMPILED. Actual all-parity face-chart point fibers.
This counts named face/grid representatives and keeps every occurrence label.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision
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

/-- The actual point of a named face chart, including boundaries and both parities. -/
def faceChartPoint (fp : TannerSubdivision.SquareID a b invI invJ u v r z × Grid S.length) :
    IntegralSheet ell S × ℕ × ℕ :=
  keyPoint S ell a b C0 (faceKey C0 S.length fp.1 fp.2.1.val fp.2.2.val)

/-- A target point and the unchanged occurrence labels uniquely determine its old face. -/
def checkTargetFace (target : IntegralSheet ell S × ℕ × ℕ) (i : I) (j : J) :
    TannerSeed.Face (IntegralSheet ell S) I J :=
  ((integralCoordinateRouter S ell (a i) (b j) target.2.1 target.2.2).symm target.1, i, j)

/-- No mixed-parity premise is needed for the actual endpoint/router identity. -/
theorem faceChartPoint_fiber_constraints
    (f : TannerSubdivision.SquareID a b invI invJ u v r z) (p : Grid S.length)
    (target : IntegralSheet ell S × ℕ × ℕ)
    (hp : faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB (f,p) = target) :
    let old := chosenFace C0 f p.1.val p.2.val
    affine (sideOfChecks ((C0).x f).1 ((C0).z f).1) S.length p.1.val p.2.val = target.2 ∧
      old = checkTargetFace S ell a b target old.2.1 old.2.2 := by
  let old := chosenFace C0 f p.1.val p.2.val
  have he := exact_keyPoint_face_point S ell a b invI invJ u v r z hOrthA hOrthB
    f p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
  change keyPoint S ell a b C0 (faceKey C0 S.length f p.1.val p.2.val) = target at hp
  rw [he] at hp
  have hcoord : affine (sideOfChecks ((C0).x f).1 ((C0).z f).1)
      S.length p.1.val p.2.val = target.2 := congrArg Prod.snd hp
  have hgroup := congrArg Prod.fst hp
  change integralCoordinateRouter S ell (a old.2.1) (b old.2.2)
    (affine (sideOfChecks ((C0).x f).1 ((C0).z f).1) S.length p.1.val p.2.val).1
    (affine (sideOfChecks ((C0).x f).1 ((C0).z f).1) S.length p.1.val p.2.val).2 old.1 = target.1 at hgroup
  rw [congrArg Prod.fst hcoord, congrArg Prod.snd hcoord] at hgroup
  have hg : old.1 = (integralCoordinateRouter S ell (a old.2.1) (b old.2.2)
      target.2.1 target.2.2).symm target.1 := by
    apply (integralCoordinateRouter S ell (a old.2.1) (b old.2.2) target.2.1 target.2.2).injective
    simpa only [Equiv.apply_symm_apply] using hgroup
  exact ⟨hcoord, Prod.ext hg rfl⟩

/-- Genuine named square occurrences and the actual at-most-two affine preimages
bound all face-point fibers independently of group order and subdivision length. -/
theorem faceChartPoint_fiber_card_le (target : IntegralSheet ell S × ℕ × ℕ) :
    (finiteFiber (faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB) target).card ≤
      8 * Fintype.card U * Fintype.card V * Fintype.card R * Fintype.card ZLoc *
        Fintype.card I * Fintype.card J := by
  classical
  let N := 4 * Fintype.card U * Fintype.card V * Fintype.card R * Fintype.card ZLoc
  have hcount (old : TannerSeed.Face (IntegralSheet ell S) I J) :
      (incidentSquares C0 old).card ≤ N :=
    (incidentSquares_card_le_occurrences C0 old).trans
      (TannerSubdivision.face_occurrence_card_le a b invI invJ u v r z hOrthA hOrthB old)
  let P := finiteFiber (faceChartPoint S ell a b invI invJ u v r z hOrthA hOrthB) target
  let A (ij : I × J) := incidentSquares C0 (checkTargetFace S ell a b target ij.1 ij.2)
  let B (ij : I × J) (f : A ij) := affinePreimage
    (sideOfChecks ((C0).x f.val).1 ((C0).z f.val).1) S.length target.2
  let T := Σ ij : I × J, Σ f : A ij, B ij f
  let lift : P → T := fun q => by
    have hm := (mem_finiteFiber _ _ _).mp q.property
    have hc := faceChartPoint_fiber_constraints S ell a b invI invJ u v r z hOrthA hOrthB
      q.val.1 q.val.2 target hm
    let old := chosenFace C0 q.val.1 q.val.2.1.val q.val.2.2.val
    have hinc : (C0).q0 q.val.1 = old ∨ (C0).q1 q.val.1 = old := by
      dsimp [old, chosenFace]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have htarget : old = checkTargetFace S ell a b target old.2.1 old.2.2 := hc.2
    rw [htarget] at hinc
    refine ⟨(old.2.1, old.2.2), ⟨⟨q.val.1, ?_⟩, ⟨q.val.2, ?_⟩⟩⟩
    · exact (mem_incidentSquares C0 _ _).mpr hinc
    · exact (mem_affinePreimage _ _ _ _).mpr hc.1
  have hinj : Function.Injective lift := by
    intro p q he
    have hf := congrArg (fun t : T => t.2.1.val) he
    have hp := congrArg (fun t : T => t.2.2.val) he
    apply Subtype.ext
    exact Prod.ext hf hp
  have hc : P.card ≤ Fintype.card T := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift hinj
  have hinner (ij : I × J) : (∑ f : A ij, (B ij f).card) ≤ 2 * N := by
    calc
      _ ≤ ∑ _f : A ij, 2 := Finset.sum_le_sum (fun f _ => affinePreimage_card_le_two _ _ _)
      _ = 2 * (A ij).card := by simp [Nat.mul_comm]
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 (hcount _)
  have hT : Fintype.card T ≤ 2 * N * Fintype.card I * Fintype.card J := by
    calc
      _ = ∑ ij : I × J, ∑ f : A ij, (B ij f).card := by
        simp only [T, Fintype.card_sigma, Fintype.card_coe]
      _ ≤ ∑ _ij : I × J, 2 * N := Finset.sum_le_sum (fun ij _ => hinner ij)
      _ = _ := by simp [Fintype.card_prod]; ring
  calc
    _ ≤ 2 * N * Fintype.card I * Fintype.card J := hc.trans hT
    _ = _ := by dsimp [N]; ring

end
end FractionalDimension.NativeCarrierCenterFibersV1
