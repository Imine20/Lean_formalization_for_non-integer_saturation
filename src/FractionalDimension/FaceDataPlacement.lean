import FractionalDimension.PhysicalCarrierPlacement

/-!
# Agreement of actual physical data placement with the face router

The globally defined QSite placement agrees exactly with the manuscript's
chosen affine half and original-group router on every mixed-parity face point.
This is proved on shared spokes as well as square interiors.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

def chosenFace {X Q Z F : Type*} (C : TannerSquares X Q Z F) (f : F) (u v : ℕ) : Q :=
  if v ≤ u then C.q0 f else C.q1 f

@[simp] theorem affine_qubit_corner_zero (side : Side) (L : ℕ) :
    affine side L L 0 = (L,L) := by
  cases side <;> apply Prod.ext <;> dsimp [affine,coordinateGap] <;> omega

@[simp] theorem affine_qubit_corner_other (side : Side) (L : ℕ) :
    affine side L 0 L = (L,L) := by
  rw [← affine_swap]
  exact affine_qubit_corner_zero side L

/-- The canonical glued data key has exactly the original chosen-half face
point, including old data, both X-spokes, and both Z-spokes. -/
theorem keyPoint_face_data (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (f : F) (u v : ℕ) (hu : u ≤ S.length) (hv : v ≤ S.length)
    (hmix : (u+v)%2=1) :
    keyPoint S ell a b C (faceKey C S.length f u v) =
      facePoint S ell a b (chosenFace C f u v)
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v).1
        (affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v).2 := by
  have hLpos := S.length_pos
  unfold faceKey
  split_ifs with h00 hL0 hLL h0L hv0 huL hvL hu0
  · exfalso
    omega
  · rcases hL0 with ⟨rfl,rfl⟩
    rw [affine_qubit_corner_zero]
    simp only [chosenFace,Nat.zero_le,↓reduceIte,keyPoint]
  · exfalso
    omega
  · rcases h0L with ⟨rfl,rfl⟩
    rw [affine_qubit_corner_other]
    have hn : ¬S.length ≤ 0 := by omega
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
    have hn : ¬S.length ≤ u := by omega
    have hcoord : affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u S.length =
        zSpokeCoordinates (C.z f).1 S.length (S.length-u) := by
      have h := affine_z_spoke_other (C.x f).1 (C.z f).1 S.length (S.length-u) (Nat.sub_le _ _)
      have heq : S.length-(S.length-u)=u := by omega
      rwa [heq] at h
    rw [hcoord]
    simp only [chosenFace,hn,↓reduceIte,keyPoint]
  · subst u
    have hn : ¬v ≤ 0 := by omega
    rw [affine_x_spoke_other]
    simp only [chosenFace,hn,↓reduceIte,keyPoint]
  · rfl

/-- Exact equality between the actual physical data placement and the affine
plus nonabelian router prescription, with no quotient-descent hypothesis. -/
theorem qubitPlacement_faceDataSite (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (hLodd : S.length%2=1) (f : F) (p : Grid S.length)
    (hmix : (p.1.val+p.2.val)%2=1) :
    qubitPlacement S ell a b C (faceDataSite C S.length hLodd f p hmix) =
      let oldFace := chosenFace C f p.1.val p.2.val
      integralRoutedCell S ell (a oldFace.2.1) (b oldFace.2.2)
        (affineDataCell (sideOfChecks (C.x f).1 (C.z f).1) S.length oldFace.1 p hmix) := by
  let oldFace := chosenFace C f p.1.val p.2.val
  let side := sideOfChecks (C.x f).1 (C.z f).1
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hkey := keyPoint_face_data S ell a b C f p.1.val p.2.val (by omega) (by omega) hmix
  have hodd := affine_mixed_parity side S.length p.1.val p.2.val (by omega) (by omega) hmix
  have hx : 2*((affine side S.length p.1.val p.2.val).1/2)+1 =
      (affine side S.length p.1.val p.2.val).1 := by omega
  have hy : 2*((affine side S.length p.1.val p.2.val).2/2)+1 =
      (affine side S.length p.1.val p.2.val).2 := by omega
  apply Cell.ext
  · change (keyPoint S ell a b C (faceKey C S.length f p.1.val p.2.val)).1 =
      integralCoordinateRouter S ell (a oldFace.2.1) (b oldFace.2.2)
        (2*((affine side S.length p.1.val p.2.val).1/2)+1)
        (2*((affine side S.length p.1.val p.2.val).2/2)+1) oldFace.1
    rw [hkey,hx,hy]
    rfl
  · apply Fin.ext
    change (keyPoint S ell a b C (faceKey C S.length f p.1.val p.2.val)).2.1/2 =
      (affine side S.length p.1.val p.2.val).1/2
    rw [hkey]
    rfl
  · apply Fin.ext
    change (keyPoint S ell a b C (faceKey C S.length f p.1.val p.2.val)).2.2/2 =
      (affine side S.length p.1.val p.2.val).2/2
    rw [hkey]
    rfl

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.keyPoint_face_data
#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement_faceDataSite