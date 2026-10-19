import FractionalDimension.FaceDataPlacement
import FractionalDimension.TannerIncidenceCoverage

/-!
# Surjectivity of the actual physical QSite carrier placement

Every carrier cell receives an actual code data qubit. The proof uses the
proved sorted-square occurrence theorem, integer affine inverse coordinates,
and the genuine nonabelian routed-cell permutation. No padding is introduced.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

def sideXBit : Side → Bool
  | .bottom | .left => false
  | .top | .right => true

def sideZBit : Side → Bool
  | .bottom | .right => false
  | .left | .top => true

@[simp] theorem sideOfChecks_bits (side : Side) : sideOfChecks (sideXBit side) (sideZBit side) = side := by
  cases side <;> rfl

/-- The inverse can always be placed in the directed upper half; swapping
then supplies the lower half without changing the affine target. -/
theorem affine_covers_cell_center_upper (L a b : ℕ) (ha : a<L) (hb : b<L) :
    ∃ side : Side, ∃ u v : ℕ, u≤L ∧ v≤L ∧ v<u ∧ (u+v)%2=1 ∧
      affine side L u v=(2*a+1,2*b+1) := by
  obtain ⟨side,u,v,hu,hv,hmix,hmap⟩ := affine_covers_cell_center L a b ha hb
  by_cases horder : v≤u
  · have hstrict : v<u := by omega
    exact ⟨side,u,v,hu,hv,hstrict,hmix,hmap⟩
  · refine ⟨side,v,u,hv,hu,by omega,?_,?_⟩
    · simpa only [Nat.add_comm] using hmix
    · rw [← affine_swap]
      exact hmap

/-- Geometric surjectivity from actual named square occurrences. The exact
matrix construction below supplies this occurrence condition from full support. -/
theorem qubitPlacement_surjective_of_occurrences (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (i0 : I) (j0 : J)
    (hocc : ∀ f : TannerSeed.Face (IntegralSheet ell S) I J, ∀ xb zb : Bool,
      ∃ sq : F, (C.x sq).1=xb ∧ (C.z sq).1=zb ∧ (C.q0 sq=f ∨ C.q1 sq=f)) :
    Function.Surjective (qubitPlacement S ell a b C) := by
  intro target
  obtain ⟨source,hroute⟩ := (integralRoutedCellEquiv S ell (a i0) (b j0)).surjective target
  let oldFace : TannerSeed.Face (IntegralSheet ell S) I J := (source.sheet,i0,j0)
  obtain ⟨side,u,v,hu,hv,hstrict,hmix,hcenter⟩ :=
    affine_covers_cell_center_upper S.length source.x.val source.y.val source.x.isLt source.y.isLt
  obtain ⟨sq,hx,hz,hface⟩ := hocc oldFace (sideXBit side) (sideZBit side)
  have hside : sideOfChecks (C.x sq).1 (C.z sq).1 = side := by rw [hx,hz]; exact sideOfChecks_bits side
  have hLodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  rcases hface with hface | hface
  · let p : Grid S.length := (⟨u,by omega⟩,⟨v,by omega⟩)
    have hchosen : chosenFace C sq p.1.val p.2.val = oldFace := by
      simp only [p,chosenFace,show v≤u by omega,↓reduceIte,hface]
    have hcell : affineDataCell side S.length oldFace.1 p hmix = source := by
      apply Cell.ext
      · rfl
      · apply Fin.ext
        have hcoord := congrArg Prod.fst hcenter
        change (affine side S.length u v).1/2 = source.x.val
        rw [hcoord]
        omega
      · apply Fin.ext
        have hcoord := congrArg Prod.snd hcenter
        change (affine side S.length u v).2/2 = source.y.val
        rw [hcoord]
        omega
    have hplace := qubitPlacement_faceDataSite S ell a b C hLodd sq p hmix
    simp only [hchosen,hside] at hplace
    rw [hcell] at hplace
    exact ⟨faceDataSite C S.length hLodd sq p hmix,hplace.trans hroute⟩
  · let p : Grid S.length := (⟨v,by omega⟩,⟨u,by omega⟩)
    have hmix' : (v+u)%2=1 := by simpa only [Nat.add_comm] using hmix
    have hchosen : chosenFace C sq p.1.val p.2.val = oldFace := by
      simp only [p,chosenFace,show ¬u≤v by omega,↓reduceIte,hface]
    have hcenter' : affine side S.length v u = (2*source.x.val+1,2*source.y.val+1) := by
      rw [← affine_swap]
      exact hcenter
    have hcell : affineDataCell side S.length oldFace.1 p hmix' = source := by
      apply Cell.ext
      · rfl
      · apply Fin.ext
        have hcoord := congrArg Prod.fst hcenter'
        change (affine side S.length v u).1/2 = source.x.val
        rw [hcoord]
        omega
      · apply Fin.ext
        have hcoord := congrArg Prod.snd hcenter'
        change (affine side S.length v u).2/2 = source.y.val
        rw [hcoord]
        omega
    have hplace := qubitPlacement_faceDataSite S ell a b C hLodd sq p hmix'
    simp only [hchosen,hside] at hplace
    rw [hcell] at hplace
    exact ⟨faceDataSite C S.length hLodd sq p hmix',hplace.trans hroute⟩

/-- The original sorted Tanner construction has nonempty physical fibers in
EVERY genuine carrier cell, using full support of the actual local rows. -/
theorem exact_qubitPlacement_surjective [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : LocalCodes.RowsFullSupport u) (hv : LocalCodes.RowsFullSupport v)
    (hr : LocalCodes.RowsFullSupport r) (hz : LocalCodes.RowsFullSupport z)
    (i0 : I) (j0 : J) :
    Function.Surjective (qubitPlacement S ell a b
      (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB)) := by
  apply qubitPlacement_surjective_of_occurrences S ell a b _ i0 j0
  exact TannerSubdivision.every_orientation_square_occurs a b invI invJ u v r z hA hB hu hv hr hz

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.affine_covers_cell_center_upper
#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement_surjective_of_occurrences
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_qubitPlacement_surjective