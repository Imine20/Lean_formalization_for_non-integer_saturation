import FractionalDimension.FaceCheckPlacement
import FractionalDimension.TannerPairTag

/-!
# Shared-edge independence of the two original face charts

The exact occurrence-labelled pairing keeps the correct generator occurrence.
Together with the supported nonabelian endpoints this makes the two affine
charts agree on their common diagonal, including both old check endpoints.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc : Type*}

theorem facePoint_diagonal_consistent_of_edge_data (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (f₀ f₁ : TannerSeed.Face (IntegralSheet ell S) I J) (x z : Bool)
    (hI : x=z → f₀.2.1=f₁.2.1) (hJ : x≠z → f₀.2.2=f₁.2.2)
    (hX : (if x then a f₀.2.1*f₀.1*b f₀.2.2 else f₀.1)=
      (if x then a f₁.2.1*f₁.1*b f₁.2.2 else f₁.1))
    (hZ : (if z then f₀.1*b f₀.2.2 else a f₀.2.1*f₀.1)=
      (if z then f₁.1*b f₁.2.2 else a f₁.2.1*f₁.1))
    (t : ℕ) :
    facePoint S ell a b f₀ (affine (sideOfChecks x z) S.length t t).1
      (affine (sideOfChecks x z) S.length t t).2 =
    facePoint S ell a b f₁ (affine (sideOfChecks x z) S.length t t).1
      (affine (sideOfChecks x z) S.length t t).2 := by
  cases x <;> cases z
  · have hi := hI rfl
    simp only [Bool.false_eq_true,↓reduceIte] at hX
    simp only [sideOfChecks,Bool.false_eq_true,↓reduceIte,affine,coordinateGap,
      Nat.sub_self,Nat.add_zero,facePoint]
    rw [hi,hX]
    exact congrArg (fun g => (g,(t+t),0))
      (integral_bottom_edge_consistent S ell (a f₁.2.1) (b f₀.2.2) (b f₁.2.2) f₁.1 ((t+t)))
  · have hj := hJ (by decide)
    simp only [Bool.false_eq_true,↓reduceIte] at hX
    simp only [sideOfChecks,Bool.false_eq_true,↓reduceIte,affine,coordinateGap,
      Nat.sub_self,Nat.add_zero,facePoint]
    rw [hj,hX]
    exact congrArg (fun g => (g,0,(t+t)))
      (integral_left_edge_consistent S ell (a f₀.2.1) (a f₁.2.1) (b f₁.2.2) f₁.1 ((t+t)))
  · have hj := hJ (by decide)
    simp only [Bool.false_eq_true,↓reduceIte] at hZ
    simp only [sideOfChecks,Bool.false_eq_true,↓reduceIte,affine,coordinateGap,
      Nat.sub_self,Nat.add_zero,Nat.sub_zero,facePoint]
    rw [hj]
    exact congrArg (fun g => (g,2*S.length,2*S.length-t-t))
      (integral_right_edge_consistent S ell (a f₀.2.1) (a f₁.2.1) (b f₁.2.2)
        f₀.1 f₁.1 hZ (2*S.length-t-t))
  · have hi := hI rfl
    simp only [↓reduceIte] at hZ
    simp only [sideOfChecks,↓reduceIte,affine,coordinateGap,
      Nat.sub_self,Nat.add_zero,Nat.sub_zero,facePoint]
    rw [hi]
    exact congrArg (fun g => (g,2*S.length-t-t,2*S.length))
      (integral_top_edge_consistent S ell (a f₁.2.1) (b f₀.2.2) (b f₁.2.2)
        f₀.1 f₁.1 hZ (2*S.length-t-t))

/-- The original exact sorted pairing supplies all shared-edge identities. -/
theorem exact_facePoint_diagonal_consistent
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : TannerSubdivision.SquareID a b invI invJ u v r z) (t : ℕ) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    facePoint S ell a b (C.q0 f)
      (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).1
      (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).2 =
    facePoint S ell a b (C.q1 f)
      (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).1
      (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length t t).2 := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  apply facePoint_diagonal_consistent_of_edge_data S ell a b (C.q0 f) (C.q1 f)
    (C.x f).1 (C.z f).1
  · exact TannerSubdivision.exactSquares_same_I_of_parts_eq a b invI invJ u v r z hA hB f
  · exact TannerSubdivision.exactSquares_same_J_of_parts_ne a b invI invJ u v r z hA hB f
  · exact (TannerSubdivision.supported_x_group a b invI invJ u v _ _ (C.xq0 f)).symm.trans
      (TannerSubdivision.supported_x_group a b invI invJ u v _ _ (C.xq1 f))
  · exact (TannerSubdivision.supported_z_group a b invI invJ r z _ _ (C.zq0 f)).symm.trans
      (TannerSubdivision.supported_z_group a b invI invJ r z _ _ (C.zq1 f))

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.facePoint_diagonal_consistent_of_edge_data
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_facePoint_diagonal_consistent