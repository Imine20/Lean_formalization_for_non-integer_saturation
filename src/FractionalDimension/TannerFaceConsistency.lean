import FractionalDimension.AffineCarrierIncidence

/-!
# Actual left-right side orientations and shared face-edge consistency

The four orientations are determined by the original X/Z corner colors.
Spoke coordinates are independent of the opposite check choice. Original
nonabelian coordinate routers agree on every common labeled LR edge.
-/

namespace FractionalDimension.TannerPlacement

open CarrierGeometry CarrierRouter

def sideOfChecks (x z : Bool) : Side :=
  if x then (if z then .top else .right) else (if z then .left else .bottom)

def xSpokeCoordinates (x : Bool) (L t : ℕ) : ℕ × ℕ :=
  if x then (2*L-t,2*L-t) else (t,t)

def zSpokeCoordinates (z : Bool) (L t : ℕ) : ℕ × ℕ :=
  if z then (t,2*L-t) else (2*L-t,t)

theorem affine_x_spoke (x z : Bool) (L t : ℕ) :
    affine (sideOfChecks x z) L t 0 = xSpokeCoordinates x L t := by
  cases x <;> cases z <;> simp [sideOfChecks,affine,xSpokeCoordinates,coordinateGap]

theorem affine_x_spoke_other (x z : Bool) (L t : ℕ) :
    affine (sideOfChecks x z) L 0 t = xSpokeCoordinates x L t := by
  rw [← affine_swap]
  exact affine_x_spoke x z L t

theorem affine_z_spoke (x z : Bool) (L t : ℕ) (ht : t ≤ L) :
    affine (sideOfChecks x z) L L (L-t) = zSpokeCoordinates z L t := by
  cases x <;> cases z <;> apply Prod.ext <;>
    dsimp [sideOfChecks,affine,zSpokeCoordinates,coordinateGap] <;> omega

theorem affine_z_spoke_other (x z : Bool) (L t : ℕ) (ht : t ≤ L) :
    affine (sideOfChecks x z) L (L-t) L = zSpokeCoordinates z L t := by
  rw [← affine_swap]
  exact affine_z_spoke x z L t ht

theorem router_bottom_independent {b m : ℕ} (A B B' : PrefixPermutation b m)
    (h : ℕ) (x : DigitWord b m) : router A B h 0 x = router A B' h 0 x := by
  funext i
  simp

theorem router_left_independent {b m : ℕ} (A A' B : PrefixPermutation b m)
    (k : ℕ) (x : DigitWord b m) : router A B 0 k x = router A' B 0 k x := by
  funext i
  simp

/-- A shared bottom edge retains its original left-generator occurrence. -/
theorem integral_bottom_edge_consistent (S : SubdivisionData) (ell : ℕ)
    (a c c' g : IntegralSheet ell S) (X : ℕ) :
    integralCoordinateRouter S ell a c X 0 g = integralCoordinateRouter S ell a c' X 0 g := by
  apply (integralPrefixEncoding ell S.ratios.length).injective
  simp only [integralCoordinateRouter, coordinateSheetRouter, completedStages_zero,
    sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact router_bottom_independent _ _ _ _ _

/-- A shared left edge retains its original right-generator occurrence. -/
theorem integral_left_edge_consistent (S : SubdivisionData) (ell : ℕ)
    (a a' c g : IntegralSheet ell S) (Y : ℕ) :
    integralCoordinateRouter S ell a c 0 Y g = integralCoordinateRouter S ell a' c 0 Y g := by
  apply (integralPrefixEncoding ell S.ratios.length).injective
  simp only [integralCoordinateRouter, coordinateSheetRouter, completedStages_zero,
    sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact router_left_independent _ _ _ _ _

/-- The top LR-edge labels agree when the original translated endpoint agrees;
other right-generator occurrences are allowed to differ. -/
theorem integral_top_edge_consistent (S : SubdivisionData) (ell : ℕ)
    (a c c' g g' : IntegralSheet ell S) (hendpoint : g*c=g'*c') (X : ℕ) :
    integralCoordinateRouter S ell a c X (2*S.length) g =
      integralCoordinateRouter S ell a c' X (2*S.length) g' := by
  rw [integralCoordinateRouter_top_boundary, integralCoordinateRouter_top_boundary, hendpoint]
  exact integral_bottom_edge_consistent S ell a c c' (g'*c') X

/-- The right LR-edge labels agree when the original translated endpoint
agrees, retaining the shared right-generator occurrence. -/
theorem integral_right_edge_consistent (S : SubdivisionData) (ell : ℕ)
    (a a' c g g' : IntegralSheet ell S) (hendpoint : a*g=a'*g') (Y : ℕ) :
    integralCoordinateRouter S ell a c (2*S.length) Y g =
      integralCoordinateRouter S ell a' c (2*S.length) Y g' := by
  rw [integralCoordinateRouter_right_boundary, integralCoordinateRouter_right_boundary, hendpoint]
  exact integral_left_edge_consistent S ell a a' c (a'*g') Y

@[simp] theorem integral_router_zero_zero (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) : integralCoordinateRouter S ell a c 0 0 g = g := by
  simp [integralCoordinateRouter,coordinateSheetRouter,sheetRouter]

@[simp] theorem integral_router_full_zero (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) : integralCoordinateRouter S ell a c (2*S.length) 0 g = a*g := by
  rw [integralCoordinateRouter_right_boundary]
  exact integral_router_zero_zero S ell a c (a*g)

@[simp] theorem integral_router_zero_full (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) : integralCoordinateRouter S ell a c 0 (2*S.length) g = g*c := by
  rw [integralCoordinateRouter_top_boundary]
  exact integral_router_zero_zero S ell a c (g*c)

@[simp] theorem integral_router_full_full (S : SubdivisionData) (ell : ℕ)
    (a c g : IntegralSheet ell S) :
    integralCoordinateRouter S ell a c (2*S.length) (2*S.length) g = a*g*c := by
  rw [integralCoordinateRouter_top_boundary,integral_router_full_zero,mul_assoc]

end FractionalDimension.TannerPlacement

#print axioms FractionalDimension.TannerPlacement.affine_x_spoke
#print axioms FractionalDimension.TannerPlacement.affine_z_spoke
#print axioms FractionalDimension.TannerPlacement.integral_bottom_edge_consistent
#print axioms FractionalDimension.TannerPlacement.integral_left_edge_consistent
#print axioms FractionalDimension.TannerPlacement.integral_top_edge_consistent
#print axioms FractionalDimension.TannerPlacement.integral_right_edge_consistent
#print axioms FractionalDimension.TannerPlacement.integral_router_full_full