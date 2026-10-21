import FractionalDimension.IntegralCoordinateRouter
import FractionalDimension.TannerAffinePlacement

/-!
# Local actual Tanner incidence and quotient carrier corners

Every source unit incidence maps to an actual carrier-cell corner. Composing
with the original integral face router preserves that quotient corner. The
actual HXsub/HZsub entries are exhibited for face representatives.
-/

namespace FractionalDimension.TannerPlacement

open CarrierGeometry CarrierRouter Subdivision

theorem affine_same_parity (side : Side) (L u v : ℕ)
    (_hu : u ≤ L) (_hv : v ≤ L) (hmix : (u+v)%2 = 0) :
    (affine side L u v).1 % 2 = 0 ∧ (affine side L u v).2 % 2 = 0 := by
  cases side <;> dsimp [affine,coordinateGap] <;> omega

/-- A unit grid edge changes either target coordinate by at most one. -/
theorem affine_unit_coordinate_bound (side : Side) (L : ℕ) (p q : Grid L)
    (hpq : gridAdj p q) :
    (affine side L p.1.val p.2.val).1 ≤ (affine side L q.1.val q.2.val).1+1 ∧
    (affine side L q.1.val q.2.val).1 ≤ (affine side L p.1.val p.2.val).1+1 ∧
    (affine side L p.1.val p.2.val).2 ≤ (affine side L q.1.val q.2.val).2+1 ∧
    (affine side L q.1.val q.2.val).2 ≤ (affine side L p.1.val p.2.val).2+1 := by
  rcases hpq with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have heq := congrArg Fin.val hy
    rcases hx with hx | hx
    · cases side <;> dsimp [affine,coordinateGap] <;> omega
    · cases side <;> dsimp [affine,coordinateGap] <;> omega
  · have heq := congrArg Fin.val hx
    rcases hy with hy | hy
    · cases side <;> dsimp [affine,coordinateGap] <;> omega
    · cases side <;> dsimp [affine,coordinateGap] <;> omega

theorem gridAdj_other_parity {L : ℕ} (p q : Grid L)
    (hp : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q) :
    (q.1.val+q.2.val)%2=0 := by
  rcases hpq with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have heq := congrArg Fin.val hy
    rcases hx with hx | hx <;> omega
  · have heq := congrArg Fin.val hx
    rcases hy with hy | hy <;> omega

/-- The actual carrier cell containing an affine mixed-parity data center. -/
def affineDataCell {H : Type*} (side : Side) (L : ℕ) (g : H) (p : Grid L)
    (hmix : (p.1.val+p.2.val)%2=1) : Cell H L :=
  ⟨g,
    ⟨(affine side L p.1.val p.2.val).1/2, by
      have hp := p.1.isLt
      have hq := p.2.isLt
      have hb := affine_bounds side L p.1.val p.2.val (by omega) (by omega)
      have ho := affine_mixed_parity side L p.1.val p.2.val (by omega) (by omega) hmix
      omega⟩,
    ⟨(affine side L p.1.val p.2.val).2/2, by
      have hp := p.1.isLt
      have hq := p.2.isLt
      have hb := affine_bounds side L p.1.val p.2.val (by omega) (by omega)
      have ho := affine_mixed_parity side L p.1.val p.2.val (by omega) (by omega) hmix
      omega⟩⟩

/-- Every adjacent source check maps to a genuine geometric corner of the
actual carrier cell containing its data qubit. -/
theorem affine_unit_check_corner {H : Type*} (side : Side) (L : ℕ) (g : H)
    (p q : Grid L) (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q) :
    CornerOf (affineDataCell side L g p hmix)
      ((affine side L q.1.val q.2.val).1/2)
      ((affine side L q.1.val q.2.val).2/2) := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have hodd := affine_mixed_parity side L p.1.val p.2.val (by omega) (by omega) hmix
  have heven := affine_same_parity side L q.1.val q.2.val (by omega) (by omega)
    (gridAdj_other_parity p q hmix hpq)
  have hstep := affine_unit_coordinate_bound side L p q hpq
  dsimp only [CornerOf,affineDataCell]
  omega

/-- The local actual unit incidence also agrees after the genuine nonabelian
coordinate router, at the exact mapped check vertex. -/
theorem integral_affine_incidence_compatible (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) (side : Side) (p q : Grid S.length)
    (hmix : (p.1.val+p.2.val)%2=1) (hpq : gridAdj p q) :
    SheetCompatible S.ratios (integralPrefixEncoding ell S.ratios.length)
      (integralRoutedCell S ell a c (affineDataCell side S.length g p hmix)).sheet
      (integralCoordinateRouter S ell a c
        (affine side S.length q.1.val q.2.val).1
        (affine side S.length q.1.val q.2.val).2 g)
      ((affine side S.length q.1.val q.2.val).1/2)
      ((affine side S.length q.1.val q.2.val).2/2) := by
  have hcorner := affine_unit_check_corner side S.length g p q hmix hpq
  have h := integralRoutedCell_corner_compatible S ell a c
    (affineDataCell side S.length g p hmix) _ _ hcorner
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have heven := affine_same_parity side S.length q.1.val q.2.val (by omega) (by omega)
    (gridAdj_other_parity p q hmix hpq)
  have hx : 2*((affine side S.length q.1.val q.2.val).1/2) =
      (affine side S.length q.1.val q.2.val).1 := by omega
  have hy : 2*((affine side S.length q.1.val q.2.val).2/2) =
      (affine side S.length q.1.val q.2.val).2 := by omega
  simpa only [hx,hy,affineDataCell] using h

/-- A face-grid representative supplies an actual deduplicated physical
matrix incidence, independently of its other incident faces. -/
theorem face_X_incidence {X Q Z F : Type*} (C : TannerSquares X Q Z F)
    (L : ℕ) (hLodd : L%2=1) (f : F) (p q : Grid L)
    (hmix : (p.1.val+p.2.val)%2=1) (hq : gridLevel q.1.val q.2.val=0)
    (hpq : gridAdj q p) :
    HXsub C L (⟨site C L (.face f q),(level_face_site C L hLodd f q).trans hq⟩)
      (faceDataSite C L hLodd f p hmix) = 1 := by
  apply (HXsub_eq_one_iff _ _ _ _).mpr
  exact ⟨.face f q,.face f p,rfl,rfl,rfl,hpq⟩

theorem face_Z_incidence {X Q Z F : Type*} (C : TannerSquares X Q Z F)
    (L : ℕ) (hLodd : L%2=1) (f : F) (p q : Grid L)
    (hmix : (p.1.val+p.2.val)%2=1) (hq : gridLevel q.1.val q.2.val=2)
    (hpq : gridAdj q p) :
    HZsub C L (⟨site C L (.face f q),(level_face_site C L hLodd f q).trans hq⟩)
      (faceDataSite C L hLodd f p hmix) = 1 := by
  apply (HZsub_eq_one_iff _ _ _ _).mpr
  exact ⟨.face f q,.face f p,rfl,rfl,rfl,hpq⟩

end FractionalDimension.TannerPlacement

#print axioms FractionalDimension.TannerPlacement.affine_unit_coordinate_bound
#print axioms FractionalDimension.TannerPlacement.affine_unit_check_corner
#print axioms FractionalDimension.TannerPlacement.integral_affine_incidence_compatible
#print axioms FractionalDimension.TannerPlacement.face_X_incidence
#print axioms FractionalDimension.TannerPlacement.face_Z_incidence