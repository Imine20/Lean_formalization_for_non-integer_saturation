import FractionalDimension.CoordinateRouter

/-!
# The actual integral-quotient face map and its cell permutation

The original left-right translations supply every action below. Geometric
face boundaries agree, each cell's four corners agree in the licensed
quotient, and coordinatewise routing permutes the actual cells.
-/

namespace FractionalDimension.CarrierRouter

open CarrierGeometry CanonicalCongruenceQuotient

abbrev IntegralSheet (ell : ℕ) (S : SubdivisionData) := GammaQuotient (ell*S.ratios.length)

noncomputable def integralCoordinateRouter (S : SubdivisionData) (ell : ℕ)
    (a c : IntegralSheet ell S) (X Y : ℕ) : IntegralSheet ell S ≃ IntegralSheet ell S :=
  coordinateSheetRouter S (integralPrefixEncoding ell S.ratios.length)
    (integralLeftPermutation ell S.ratios.length a)
    (integralRightPermutation ell S.ratios.length c) X Y

theorem integralCoordinateRouter_top_boundary (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) (X : ℕ) :
    integralCoordinateRouter S ell a c X (2*S.length) g =
      integralCoordinateRouter S ell a c X 0 (g*c) := by
  have ht := coordinateRouter_top_boundary S (integralPrefixEncoding ell S.ratios.length)
    (integralLeftPermutation ell S.ratios.length a)
    (integralRightPermutation ell S.ratios.length c) X g
  have htranslate : (integralPrefixEncoding ell S.ratios.length).symm
      ((integralRightPermutation ell S.ratios.length c).perm
        (integralPrefixEncoding ell S.ratios.length g)) = g*c := by
    change (integralPrefixEncoding ell S.ratios.length).symm
      (integralPrefixEncoding ell S.ratios.length
        ((integralPrefixEncoding ell S.ratios.length).symm
          (integralPrefixEncoding ell S.ratios.length g)*c)) = g*c
    simp only [Equiv.symm_apply_apply]
  simpa only [integralCoordinateRouter, htranslate] using ht

theorem integralCoordinateRouter_right_boundary (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) (Y : ℕ) :
    integralCoordinateRouter S ell a c (2*S.length) Y g =
      integralCoordinateRouter S ell a c 0 Y (a*g) := by
  have ht := coordinateRouter_right_boundary S (integralPrefixEncoding ell S.ratios.length)
    (integralLeftPermutation ell S.ratios.length a)
    (integralRightPermutation ell S.ratios.length c)
    (integral_translations_commute ell S.ratios.length a c) Y g
  have htranslate : (integralPrefixEncoding ell S.ratios.length).symm
      ((integralLeftPermutation ell S.ratios.length a).perm
        (integralPrefixEncoding ell S.ratios.length g)) = a*g := by
    change (integralPrefixEncoding ell S.ratios.length).symm
      (integralPrefixEncoding ell S.ratios.length
        (a*(integralPrefixEncoding ell S.ratios.length).symm
          (integralPrefixEncoding ell S.ratios.length g))) = a*g
    simp only [Equiv.symm_apply_apply]
  simpa only [integralCoordinateRouter, htranslate] using ht

noncomputable def integralRoutedCell (S : SubdivisionData) (ell : ℕ)
    (a c : IntegralSheet ell S) (v : Cell (IntegralSheet ell S) S.length) :
    Cell (IntegralSheet ell S) S.length :=
  ⟨integralCoordinateRouter S ell a c (2*v.x.val+1) (2*v.y.val+1) v.sheet,v.x,v.y⟩

/-- Each fixed original generator pair gives a permutation of all genuine
carrier cells; no carrier cell is absent from the routed face images. -/
noncomputable def integralRoutedCellEquiv (S : SubdivisionData) (ell : ℕ)
    (a c : IntegralSheet ell S) :
    Cell (IntegralSheet ell S) S.length ≃ Cell (IntegralSheet ell S) S.length where
  toFun := integralRoutedCell S ell a c
  invFun v := ⟨(integralCoordinateRouter S ell a c (2*v.x.val+1) (2*v.y.val+1)).symm v.sheet,v.x,v.y⟩
  left_inv v := by
    apply Cell.ext
    · exact Equiv.symm_apply_apply _ _
    · rfl
    · rfl
  right_inv v := by
    apply Cell.ext
    · exact Equiv.apply_symm_apply _ _
    · rfl
    · rfl

/-- Exact four-corner quotient consistency for the original integral face map. -/
theorem integralRoutedCell_corner_compatible (S : SubdivisionData) (ell : ℕ)
    (a c : IntegralSheet ell S) (v : Cell (IntegralSheet ell S) S.length)
    (X Y : ℕ) (hcorner : CornerOf v X Y) :
    SheetCompatible S.ratios (integralPrefixEncoding ell S.ratios.length)
      (integralRoutedCell S ell a c v).sheet
      (integralCoordinateRouter S ell a c (2*X) (2*Y) v.sheet) X Y :=
  coordinateRouter_center_corner_compatible S (integralPrefixEncoding ell S.ratios.length)
    (integralLeftPermutation ell S.ratios.length a)
    (integralRightPermutation ell S.ratios.length c) v X Y hcorner

end FractionalDimension.CarrierRouter

#print axioms FractionalDimension.CarrierRouter.integralCoordinateRouter_top_boundary
#print axioms FractionalDimension.CarrierRouter.integralCoordinateRouter_right_boundary
#print axioms FractionalDimension.CarrierRouter.integralRoutedCell_corner_compatible
#print axioms FractionalDimension.CarrierRouter.integralRoutedCellEquiv