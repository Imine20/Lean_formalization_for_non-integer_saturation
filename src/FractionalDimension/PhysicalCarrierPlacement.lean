import FractionalDimension.TannerFaceConsistency
import FractionalDimension.TannerSubdivision

/-!
# Canonical placement of the actual physical QSite data

Placement is defined on the already glued siteKey of the original subdivision.
No carrier qubit is added. Bounds and odd-odd parity are proved on all actual
raw representatives before constructing the carrier cell coordinates.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

variable {I J U V R ZLoc F : Type*}

noncomputable def facePoint (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (f : TannerSeed.Face (IntegralSheet ell S) I J) (X Y : ℕ) :
    IntegralSheet ell S × ℕ × ℕ :=
  (integralCoordinateRouter S ell (a f.2.1) (b f.2.2) X Y f.1,X,Y)

noncomputable def keyPoint (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F) :
    VertexKey (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F →
        IntegralSheet ell S × ℕ × ℕ
  | .oldX x => if x.1 then (x.2.1,2*S.length,2*S.length) else (x.2.1,0,0)
  | .oldQ f => facePoint S ell a b f S.length S.length
  | .oldZ z => if z.1 then (z.2.1,0,2*S.length) else (z.2.1,2*S.length,0)
  | .xEdge x f t =>
      let p := xSpokeCoordinates x.1 S.length t
      facePoint S ell a b f p.1 p.2
  | .zEdge z f t =>
      let p := zSpokeCoordinates z.1 S.length t
      facePoint S ell a b f p.1 p.2
  | .interior f u v =>
      let oldFace := if v ≤ u then C.q0 f else C.q1 f
      let p := affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v
      facePoint S ell a b oldFace p.1 p.2


def keyCoordinates {X Q Z F : Type*} (L : ℕ)
    (C : TannerSquares (Bool × X) Q (Bool × Z) F) : VertexKey (Bool × X) Q (Bool × Z) F → ℕ × ℕ
  | .oldX x => if x.1 then (2*L,2*L) else (0,0)
  | .oldQ _ => (L,L)
  | .oldZ z => if z.1 then (0,2*L) else (2*L,0)
  | .xEdge x _ t => xSpokeCoordinates x.1 L t
  | .zEdge z _ t => zSpokeCoordinates z.1 L t
  | .interior f u v => affine (sideOfChecks (C.x f).1 (C.z f).1) L u v

theorem keyPoint_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (k : VertexKey (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F) :
    (keyPoint S ell a b C k).2 = keyCoordinates S.length C k := by
  cases k with
  | oldX x => cases hx : x.1 <;> simp only [keyPoint,keyCoordinates,hx,Bool.false_eq_true,↓reduceIte]
  | oldZ z => cases hz : z.1 <;> simp only [keyPoint,keyCoordinates,hz,Bool.false_eq_true,↓reduceIte]
  | oldQ f => rfl
  | xEdge x f t => rfl
  | zEdge z f t => rfl
  | interior f u v => rfl
def DataPointBounds (L : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1%2=1 ∧ p.2%2=1 ∧ p.1≤2*L ∧ p.2≤2*L


set_option maxHeartbeats 2000000 in
theorem keyCoordinates_face_coordinates {X Q Z F : Type*} (L : ℕ)
    (C : TannerSquares (Bool × X) Q (Bool × Z) F)
    (f : F) (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    keyCoordinates L C (faceKey C L f u v) =
      affine (sideOfChecks (C.x f).1 (C.z f).1) L u v := by
  cases hx : (C.x f).1 <;> cases hz : (C.z f).1 <;>
    unfold faceKey <;> split_ifs <;> apply Prod.ext <;>
    dsimp [keyCoordinates,sideOfChecks,xSpokeCoordinates,zSpokeCoordinates,affine,coordinateGap] <;>
    (try simp only [hx,hz,Bool.false_eq_true,↓reduceIte]) <;> omega
/-- The canonical key has the manuscript's exact affine coordinates on each
actual face, including all four shared spokes and all old corners. -/
theorem keyPoint_face_coordinates (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (f : F) (u v : ℕ) (hu : u ≤ S.length) (hv : v ≤ S.length) :
    (keyPoint S ell a b C (faceKey C S.length f u v)).2 =
      affine (sideOfChecks (C.x f).1 (C.z f).1) S.length u v := by
  rw [keyPoint_coordinates]
  exact keyCoordinates_face_coordinates S.length C f u v hu hv

/-- Every actual raw data representative maps to a genuine odd-odd carrier
cell center inside the square; this includes original data and shared spokes. -/
theorem raw_data_point_bounds (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (r : RawVertex C S.length) (hr : keyLevel (rawKey C S.length r)=1) :
    DataPointBounds S.length (keyPoint S ell a b C (rawKey C S.length r)).2 := by
  have hLodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hL0 : S.length ≠ 0 := ne_of_gt S.length_pos
  rw [keyPoint_coordinates]
  cases r with
  | oldX x => simp [rawKey,keyLevel] at hr
  | oldZ z => simp [rawKey,keyLevel] at hr
  | oldQ f =>
    dsimp [rawKey,keyCoordinates,DataPointBounds]
    omega
  | xEdge e t =>
    have ht := t.isLt
    by_cases ht0 : t.val=0
    · simp [rawKey,ht0,keyLevel] at hr
    · by_cases htL : t.val=S.length
      · simp only [rawKey,htL,hL0,↓reduceIte,keyCoordinates,DataPointBounds]
        omega
      · have hodd : t.val%2=1 := by
          simp only [rawKey,ht0,htL,↓reduceIte,keyLevel] at hr
          split_ifs at hr
          all_goals omega
        simp only [rawKey,ht0,htL,↓reduceIte]
        cases hx : e.val.1.1 <;>
          dsimp [keyCoordinates,xSpokeCoordinates,DataPointBounds] <;>
          simp only [hx,Bool.false_eq_true,↓reduceIte] <;> omega
  | zEdge e t =>
    have ht := t.isLt
    by_cases ht0 : t.val=0
    · simp [rawKey,ht0,keyLevel] at hr
    · by_cases htL : t.val=S.length
      · simp only [rawKey,htL,hL0,↓reduceIte,keyCoordinates,DataPointBounds]
        omega
      · have hodd : t.val%2=1 := by
          simp only [rawKey,ht0,htL,↓reduceIte,keyLevel] at hr
          split_ifs at hr
          all_goals omega
        simp only [rawKey,ht0,htL,↓reduceIte]
        cases hz : e.val.1.1 <;>
          dsimp [keyCoordinates,zSpokeCoordinates,DataPointBounds] <;>
          simp only [hz,Bool.false_eq_true,↓reduceIte] <;> omega
  | face f p =>
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    have hgrid : gridLevel p.1.val p.2.val=1 := by
      exact (faceKey_level C S.length hLodd f p.1.val p.2.val (by omega) (by omega)).symm.trans hr
    have hmix : (p.1.val+p.2.val)%2=1 := by
      unfold gridLevel at hgrid
      split_ifs at hgrid <;> omega
    change DataPointBounds S.length (keyCoordinates S.length C (faceKey C S.length f p.1.val p.2.val))
    rw [← keyPoint_coordinates S ell a b C (faceKey C S.length f p.1.val p.2.val)]
    rw [keyPoint_face_coordinates S ell a b C f _ _ (by omega) (by omega)]
    have hb := affine_bounds (sideOfChecks (C.x f).1 (C.z f).1)
      S.length p.1.val p.2.val (by omega) (by omega)
    have ho := affine_mixed_parity (sideOfChecks (C.x f).1 (C.z f).1)
      S.length p.1.val p.2.val (by omega) (by omega) hmix
    exact ⟨ho.1,ho.2,hb.1,hb.2⟩

/-- The already glued physical Site has a well-defined canonical placement. -/
theorem site_data_point_bounds (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (v : Site C S.length) (hv : level C S.length v=1) :
    DataPointBounds S.length (keyPoint S ell a b C (siteKey C S.length v)).2 := by
  induction v using Quotient.inductionOn with
  | h r => exact raw_data_point_bounds S ell a b C r hv

/-- A genuine placement of exactly the physical QSite data into actual carrier
cells. No background qubits, auxiliary data type, or placement premise is used. -/
noncomputable def qubitPlacement (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (q : QSite C S.length) : Cell (IntegralSheet ell S) S.length :=
  let p := keyPoint S ell a b C (siteKey C S.length q.val)
  ⟨p.1,⟨p.2.1/2,by
    have h := site_data_point_bounds S ell a b C q.val q.property
    change DataPointBounds S.length p.2 at h
    rcases h with ⟨h1,h2,h3,h4⟩
    omega⟩,⟨p.2.2/2,by
    have h := site_data_point_bounds S ell a b C q.val q.property
    change DataPointBounds S.length p.2 at h
    rcases h with ⟨h1,h2,h3,h4⟩
    omega⟩⟩

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.keyPoint_face_coordinates
#print axioms FractionalDimension.TannerPhysicalPlacement.raw_data_point_bounds
#print axioms FractionalDimension.TannerPhysicalPlacement.site_data_point_bounds
#print axioms FractionalDimension.TannerPhysicalPlacement.qubitPlacement