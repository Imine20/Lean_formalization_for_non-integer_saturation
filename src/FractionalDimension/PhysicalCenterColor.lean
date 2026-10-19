import FractionalDimension.PhysicalCheckCenters

/-!
# Pauli color of actual routed and quotient carrier check centers

The quotient identifies sheets only at identical coordinates.  Its coordinate
color distinguishes every actual physical X check from every actual Z check,
including old checks, incidence spokes and strict named face interiors.
-/

namespace FractionalDimension.CarrierGeometry

/-- The native carrier vertex color, well defined on the actual sheet quotient. -/
def carrierVertexColor {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) : CarrierVertex js encode → ℕ :=
  Quotient.lift (fun p : RawCarrierVertex H js.prod => (p.2.1.val + p.2.2.val) % 2)
    (fun p q h => by change (p.2.1.val+p.2.2.val)%2=(q.2.1.val+q.2.2.val)%2; rw [h.1])

@[simp] theorem carrierVertexColor_mk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (X Y : Fin (js.prod+1)) :
    carrierVertexColor encode (carrierVertexMk encode g X Y) = (X.val+Y.val)%2 := rfl

end FractionalDimension.CarrierGeometry

namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision

/-- Color expressed in the doubled native coordinates used by the router. -/
def doubledPointColor (p : ℕ × ℕ) : ℕ := (p.1/2 + p.2/2)%2

/-- Every check-colored affine grid point has its original CSS sector color. -/
theorem affine_check_color (side : Side) (L u v : ℕ) (hu : u ≤ L) (hv : v ≤ L)
    (hcheck : gridLevel u v ≠ 1) :
    doubledPointColor (affine side L u v) = gridLevel u v / 2 := by
  cases side <;> dsimp [doubledPointColor, affine, coordinateGap] <;>
    unfold gridLevel at hcheck ⊢ <;> split_ifs at hcheck ⊢ <;> omega

/-- Actual raw check representatives preserve color before quotienting. -/
theorem raw_check_coordinate_color {X Q Z F : Type*}
    (C : TannerSquares (Bool × X) Q (Bool × Z) F) (L : ℕ) (hodd : L%2=1)
    (v : RawVertex C L) (hcheck : keyLevel (rawKey C L v) ≠ 1) :
    doubledPointColor (keyCoordinates L C (rawKey C L v)) = keyLevel (rawKey C L v)/2 := by
  cases v with
  | oldX x =>
      cases hx : x.1 <;> dsimp [rawKey, keyCoordinates, keyLevel, doubledPointColor] <;>
        (simp only [hx, Bool.false_eq_true, ↓reduceIte]; try omega)
  | oldZ z =>
      cases hz : z.1 <;> dsimp [rawKey, keyCoordinates, keyLevel, doubledPointColor] <;>
        simp only [hz, Bool.false_eq_true, ↓reduceIte] <;> omega
  | oldQ q => simp [rawKey, keyLevel] at hcheck
  | xEdge e t =>
      have ht := t.isLt
      simp only [rawKey] at hcheck ⊢
      split_ifs at hcheck ⊢ <;>
        dsimp [keyLevel, keyCoordinates, xSpokeCoordinates, doubledPointColor] at hcheck ⊢ <;>
        (try split_ifs at hcheck ⊢) <;> omega
  | zEdge e t =>
      have ht := t.isLt
      simp only [rawKey] at hcheck ⊢
      split_ifs at hcheck ⊢ <;>
        dsimp [keyLevel, keyCoordinates, zSpokeCoordinates, doubledPointColor] at hcheck ⊢ <;>
        (try split_ifs at hcheck ⊢) <;> omega
  | face f p =>
      have hu : p.1.val ≤ L := by have := p.1.isLt; omega
      have hv : p.2.val ≤ L := by have := p.2.isLt; omega
      change doubledPointColor (keyCoordinates L C (faceKey C L f p.1.val p.2.val)) =
        keyLevel (faceKey C L f p.1.val p.2.val)/2
      rw [keyCoordinates_face_coordinates L C f _ _ hu hv,
        faceKey_level C L hodd f p.1.val p.2.val hu hv]
      apply affine_check_color _ _ _ _ hu hv
      simpa only [rawKey, faceKey_level C L hodd f p.1.val p.2.val hu hv] using hcheck

/-- The color identity holds on every actual glued physical check site. -/
theorem site_check_coordinate_color {X Q Z F : Type*}
    (C : TannerSquares (Bool × X) Q (Bool × Z) F) (L : ℕ) (hodd : L%2=1)
    (v : Site C L) (hcheck : level C L v ≠ 1) :
    doubledPointColor (keyCoordinates L C (siteKey C L v)) = level C L v/2 := by
  induction v using Quotient.inductionOn with
  | h v => exact raw_check_coordinate_color C L hodd v hcheck

variable {I J U V R ZLoc F : Type*}

/-- The actual coordinate router and carrier quotient preserve the sector color. -/
theorem checkCenter_color (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (v : Site C S.length) (hv : level C S.length v ≠ 1) :
    carrierVertexColor (integralPrefixEncoding ell S.ratios.length)
      (checkCenter S ell a b C v hv) = level C S.length v / 2 := by
  change doubledPointColor (keyPoint S ell a b C (siteKey C S.length v)).2 = _
  rw [keyPoint_coordinates]
  apply site_check_coordinate_color C S.length _ v hv
  obtain ⟨k,hk⟩ := S.length_odd
  omega

theorem xCheckCenter_color (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (x : XSite C S.length) :
    carrierVertexColor (integralPrefixEncoding ell S.ratios.length)
      (xCheckCenter S ell a b C x) = 0 := by
  rw [xCheckCenter, checkCenter_color, x.property]

theorem zCheckCenter_color (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (z : ZSite C S.length) :
    carrierVertexColor (integralPrefixEncoding ell S.ratios.length)
      (zCheckCenter S ell a b C z) = 1 := by
  rw [zCheckCenter, checkCenter_color, z.property]

/-- An actual X check and actual Z check can never have the same carrier center. -/
theorem xCheckCenter_ne_zCheckCenter (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (x : XSite C S.length) (z : ZSite C S.length) :
    xCheckCenter S ell a b C x ≠ zCheckCenter S ell a b C z := by
  intro heq
  have hc := congrArg (carrierVertexColor (integralPrefixEncoding ell S.ratios.length)) heq
  rw [xCheckCenter_color, zCheckCenter_color] at hc
  omega


/-- Actual same-center checks have the same X/Z sum label. -/
theorem same_center_same_sector (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (i j : XSite C S.length ⊕ ZSite C S.length)
    (hcenter : Sum.elim (xCheckCenter S ell a b C) (zCheckCenter S ell a b C) i =
      Sum.elim (xCheckCenter S ell a b C) (zCheckCenter S ell a b C) j) :
    i.isLeft = j.isLeft := by
  cases i with
  | inl x =>
      cases j with
      | inl y => rfl
      | inr z => exact False.elim (xCheckCenter_ne_zCheckCenter S ell a b C x z hcenter)
  | inr z =>
      cases j with
      | inl x => exact False.elim (xCheckCenter_ne_zCheckCenter S ell a b C x z hcenter.symm)
      | inr w => rfl

/-- The original physical matrix row on the actual QSite labels. -/
noncomputable def physicalRowPauli {X Q Z F : Type*}
    (C : TannerSquares X Q Z F) (L : ℕ) :
    XSite C L ⊕ ZSite C L → (QSite C L → F2) × (QSite C L → F2)
  | .inl x => (HXsub C L x, 0)
  | .inr z => (0, HZsub C L z)

/-- Every actual same-center pair sum is still a pure CSS row, with no
assumed coloring or restriction on the original matrix rows. -/
theorem same_center_row_sum_pure (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    (i j : XSite C S.length ⊕ ZSite C S.length)
    (hcenter : Sum.elim (xCheckCenter S ell a b C) (zCheckCenter S ell a b C) i =
      Sum.elim (xCheckCenter S ell a b C) (zCheckCenter S ell a b C) j) :
    (physicalRowPauli C S.length i + physicalRowPauli C S.length j).1 = 0 ∨
      (physicalRowPauli C S.length i + physicalRowPauli C S.length j).2 = 0 := by
  have hsector := same_center_same_sector S ell a b C i j hcenter
  cases i <;> cases j <;> simp_all [physicalRowPauli]
end FractionalDimension.TannerPhysicalPlacement