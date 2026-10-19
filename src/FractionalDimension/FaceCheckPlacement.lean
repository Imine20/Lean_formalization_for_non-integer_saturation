import FractionalDimension.ExactPhysicalFibers

/-!
# Canonical physical check points agree with original face charts

Actual supported seed rows fix their group endpoints. Therefore canonical
key placement agrees with the selected affine/router face chart at every
source point, including all original X/Z corners and shared spokes.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

theorem affine_x_check_corner (x z : Bool) (L : ℕ) :
    affine (sideOfChecks x z) L 0 0 = if x then (2*L,2*L) else (0,0) := by
  cases x <;> cases z <;> simp [sideOfChecks,affine,coordinateGap]

theorem affine_z_check_corner (x z : Bool) (L : ℕ) :
    affine (sideOfChecks x z) L L L = if z then (0,2*L) else (2*L,0) := by
  cases x <;> cases z <;> apply Prod.ext <;>
    dsimp [sideOfChecks,affine,coordinateGap] <;> omega

/-- Canonical physical placement agrees with the chosen-half face chart at
all source points if its old endpoints have their actual group values. -/
theorem keyPoint_face_point_of_endpoints (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (hX : ∀ f, (C.x f).2.1 = if (C.x f).1 then
      a (C.q0 f).2.1*(C.q0 f).1*b (C.q0 f).2.2 else (C.q0 f).1)
    (hZ : ∀ f, (C.z f).2.1 = if (C.z f).1 then
      (C.q0 f).1*b (C.q0 f).2.2 else a (C.q0 f).2.1*(C.q0 f).1)
    (f : F) (u v : ℕ) (hu : u≤S.length) (hv : v≤S.length) :
    keyPoint S ell a b C (faceKey C S.length f u v) =
      facePoint S ell a b (chosenFace C f u v)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v).2 := by
  have hLpos := S.length_pos
  unfold faceKey
  split_ifs with h00 hL0 hLL h0L hv0 huL hvL hu0
  · rcases h00 with ⟨rfl,rfl⟩
    rw [affine_x_check_corner]
    have hxgroup := hX f
    cases hx : (C.x f).1 <;>
      simp [keyPoint,chosenFace,facePoint,hx] at hxgroup ⊢ <;> exact hxgroup
  · rcases hL0 with ⟨rfl,rfl⟩
    rw [affine_qubit_corner_zero]
    simp only [chosenFace,Nat.zero_le,↓reduceIte,keyPoint]
  · rcases hLL with ⟨rfl,rfl⟩
    rw [affine_z_check_corner]
    have hzgroup := hZ f
    cases hz : (C.z f).1 <;>
      simp [keyPoint,chosenFace,facePoint,hz] at hzgroup ⊢ <;> exact hzgroup
  · rcases h0L with ⟨rfl,rfl⟩
    rw [affine_qubit_corner_other]
    have hn : ¬S.length≤0 := by omega
    simp only [chosenFace,hn,↓reduceIte,keyPoint]
  · subst v
    rw [affine_x_spoke]
    simp only [chosenFace,Nat.zero_le,↓reduceIte,keyPoint]
  · subst u
    have hcoord : affine (sideOfChecks (C.x f).1 (C.z f).1) S.length S.length v =
        zSpokeCoordinates (C.z f).1 S.length (S.length-v) := by
      have h := affine_z_spoke (C.x f).1 (C.z f).1 S.length (S.length-v) (Nat.sub_le _ _)
      have heq : S.length-(S.length-v)=v := by omega
      rwa [heq] at h
    rw [hcoord]
    simp only [chosenFace,hv,↓reduceIte,keyPoint]
  · subst v
    have hn : ¬S.length≤u := by omega
    have hcoord : affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u S.length =
        zSpokeCoordinates (C.z f).1 S.length (S.length-u) := by
      have h := affine_z_spoke_other (C.x f).1 (C.z f).1 S.length (S.length-u) (Nat.sub_le _ _)
      have heq : S.length-(S.length-u)=u := by omega
      rwa [heq] at h
    rw [hcoord]
    simp only [chosenFace,hn,↓reduceIte,keyPoint]
  · subst u
    have hn : ¬v≤0 := by omega
    rw [affine_x_spoke_other]
    simp only [chosenFace,hn,↓reduceIte,keyPoint]
  · rfl

/-- The actual printed four-corner seed matrices discharge the endpoint
premises internally, so no check-placement hypothesis remains. -/
theorem exact_keyPoint_face_point [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z)
    (x y : ℕ) (hx : x≤S.length) (hy : y≤S.length) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    keyPoint S ell a b C (faceKey C S.length f x y) =
      facePoint S ell a b (chosenFace C f x y)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length x y).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length x y).2 := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  apply keyPoint_face_point_of_endpoints S ell a b C
  · intro sq
    have hinc : TannerSeed.xEntry a b invI invJ u v (C.x sq) (C.q0 sq)=1 := C.xq0 sq
    exact TannerSubdivision.supported_x_group a b invI invJ u v _ _ hinc
  · intro sq
    have hinc : TannerSeed.zEntry a b invI invJ r z (C.z sq) (C.q0 sq)=1 := C.zq0 sq
    exact TannerSubdivision.supported_z_group a b invI invJ r z _ _ hinc
  · exact hx
  · exact hy

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.keyPoint_face_point_of_endpoints
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_keyPoint_face_point