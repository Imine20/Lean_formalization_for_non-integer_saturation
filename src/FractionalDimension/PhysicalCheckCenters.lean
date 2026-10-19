import FractionalDimension.PhysicalCarrierPlacement
import FractionalDimension.CarrierVertices

namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision
variable {I J U V R ZLoc F : Type*}

/-- Actual checks map to even-even, bounded native carrier vertices. -/
def CheckPointBounds (L : ℕ) (p : ℕ×ℕ) : Prop :=
  p.1%2=0 ∧ p.2%2=0 ∧ p.1≤2*L ∧ p.2≤2*L

theorem affine_check_parity (side : Side) (L u v : ℕ)
    (heven : (u+v)%2=0) :
    (affine side L u v).1%2=0 ∧ (affine side L u v).2%2=0 := by
  cases side <;> dsimp [affine,coordinateGap] <;> omega

theorem raw_check_point_bounds (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (r : RawVertex C S.length) (hr : keyLevel (rawKey C S.length r)≠1) :
    CheckPointBounds S.length (keyPoint S ell a b C (rawKey C S.length r)).2 := by
  have hLodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hL0 : S.length≠0 := ne_of_gt S.length_pos
  rw [keyPoint_coordinates]
  cases r with
  | oldX x =>
    cases hx : x.1 <;> dsimp [rawKey,keyCoordinates,CheckPointBounds] <;>
      simp only [hx,Bool.false_eq_true,↓reduceIte] <;> norm_num
  | oldZ z =>
    cases hz : z.1 <;> dsimp [rawKey,keyCoordinates,CheckPointBounds] <;>
      simp only [hz,Bool.false_eq_true,↓reduceIte] <;> norm_num
  | oldQ f => simp [rawKey,keyLevel] at hr
  | xEdge e t =>
    have ht := t.isLt
    by_cases ht0 : t.val=0
    · cases hx : e.val.1.1 <;>
        simp only [rawKey,ht0,↓reduceIte,keyCoordinates,CheckPointBounds,hx,
          Bool.false_eq_true,↓reduceIte] <;> norm_num
    · by_cases htL : t.val=S.length
      · simp only [rawKey,htL,hL0,↓reduceIte,keyLevel] at hr
        exact (hr rfl).elim
      · have heven : t.val%2=0 := by
          simp only [rawKey,ht0,htL,↓reduceIte,keyLevel] at hr
          split_ifs at hr <;> omega
        simp only [rawKey,ht0,htL,↓reduceIte]
        cases hx : e.val.1.1 <;>
          dsimp [keyCoordinates,xSpokeCoordinates,CheckPointBounds] <;>
          simp only [hx,Bool.false_eq_true,↓reduceIte] <;> norm_num <;> omega
  | zEdge e t =>
    have ht := t.isLt
    by_cases ht0 : t.val=0
    · cases hz : e.val.1.1 <;>
        simp only [rawKey,ht0,↓reduceIte,keyCoordinates,CheckPointBounds,hz,
          Bool.false_eq_true,↓reduceIte] <;> norm_num
    · by_cases htL : t.val=S.length
      · simp only [rawKey,htL,hL0,↓reduceIte,keyLevel] at hr
        exact (hr rfl).elim
      · have heven : t.val%2=0 := by
          simp only [rawKey,ht0,htL,↓reduceIte,keyLevel] at hr
          split_ifs at hr <;> omega
        simp only [rawKey,ht0,htL,↓reduceIte]
        cases hz : e.val.1.1 <;>
          dsimp [keyCoordinates,zSpokeCoordinates,CheckPointBounds] <;>
          simp only [hz,Bool.false_eq_true,↓reduceIte] <;> norm_num <;> omega
  | face f p =>
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    have hgrid : gridLevel p.1.val p.2.val≠1 := by
      intro hg
      exact hr ((faceKey_level C S.length hLodd f p.1.val p.2.val (by omega) (by omega)).trans hg)
    have heven : (p.1.val+p.2.val)%2=0 := by
      unfold gridLevel at hgrid
      split_ifs at hgrid <;> omega
    change CheckPointBounds S.length (keyCoordinates S.length C (faceKey C S.length f p.1.val p.2.val))
    rw [keyCoordinates_face_coordinates S.length C f _ _ (by omega) (by omega)]
    have hb := affine_bounds (sideOfChecks (C.x f).1 (C.z f).1)
      S.length p.1.val p.2.val (by omega) (by omega)
    have he := affine_check_parity (sideOfChecks (C.x f).1 (C.z f).1)
      S.length p.1.val p.2.val heven
    exact ⟨he.1,he.2,hb.1,hb.2⟩

theorem site_check_point_bounds (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (v : Site C S.length) (hv : level C S.length v≠1) :
    CheckPointBounds S.length (keyPoint S ell a b C (siteKey C S.length v)).2 := by
  induction v using Quotient.inductionOn with
  | h r => exact raw_check_point_bounds S ell a b C r hv

/-- The true carrier vertex before taking licensed-wall identifications. -/
noncomputable def nativeCheckPoint (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (v : Site C S.length) (hv : level C S.length v≠1) :
    RawCarrierVertex (IntegralSheet ell S) S.length :=
  let p := keyPoint S ell a b C (siteKey C S.length v)
  ⟨p.1,⟨p.2.1/2,by
    have hb := site_check_point_bounds S ell a b C v hv
    change CheckPointBounds S.length p.2 at hb
    rcases hb with ⟨_,_,hx,_⟩
    omega⟩,⟨p.2.2/2,by
    have hb := site_check_point_bounds S ell a b C v hv
    change CheckPointBounds S.length p.2 at hb
    rcases hb with ⟨_,_,_,hy⟩
    omega⟩⟩

/-- Canonical center in the actual quotient carrier, on the same physical check. -/
noncomputable def checkCenter (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (v : Site C S.length) (hv : level C S.length v≠1) :
    CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length) :=
  let p := nativeCheckPoint S ell a b C v hv
  carrierVertexMk (integralPrefixEncoding ell S.ratios.length) p.1 p.2.1 p.2.2

noncomputable def xCheckCenter (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (x : XSite C S.length) :=
  checkCenter S ell a b C x.val (by have := x.property; omega)

noncomputable def zCheckCenter (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (z : ZSite C S.length) :=
  checkCenter S ell a b C z.val (by have := z.property; omega)

end FractionalDimension.TannerPhysicalPlacement
