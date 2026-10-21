import FractionalDimension.PhysicalStarSpheres
import FractionalDimension.AllRadiusSphere

/-!
All-radius pointwise sphere bounds on the actual physical CSS star graph,
with the native balanced-carrier bounds proved internally. No metric,
fiber, graph-realization, or sphere estimate is a hypothesis.
-/
namespace FractionalDimension.TannerPhysicalPlacement
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport
open CliqueBlowupSpheres
noncomputable section
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
  (invI : I≃I) (invJ : J≃J)
  (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
  (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C0" => TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
local notation "P0" => SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
local notation "π0" => SubdivisionStarGraph.qubitLabelPlacement S ell a b invI invJ u v r z hA hB
local notation "G0" => cellGraph S.ratios (integralPrefixEncoding ell S.ratios.length)
local notation "ν0" => 8*Fintype.card I*Fintype.card J*Fintype.card U*
  Fintype.card V*Fintype.card R*Fintype.card ZLoc

theorem balanced_actual_star_sphere_bounds
    {lo hi : ℕ} {theta alpha : ℝ} (hell : 0<ell)
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0<alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (m : ℕ)
    (hrecipe : S=balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)
    (q : Fin (Fintype.card (QSite C0 S.length))) (rad : ℕ) (hrad : 1≤rad) :
    ((sphere (P0).graph q rad).card:ℝ) ≤
        (ν0:ℝ)*(allSphereUpper lo hi (CongruenceDigits.branching ell) alpha+1)*
          (rad:ℝ)^(alpha+1) ∧
      (rad ≤ (S.length-1)/2 →
        allSphereLower lo hi alpha*(rad:ℝ)^(alpha+1) ≤
          ((sphere (P0).graph q rad).card:ℝ)) := by
  have hcell :
      ((sphere G0 (π0 q) rad).card:ℝ) ≤
        allSphereUpper lo hi (CongruenceDigits.branching ell) alpha*(rad:ℝ)^(alpha+1) ∧
      (rad ≤ (S.length-1)/2 →
        allSphereLower lo hi alpha*(rad:ℝ)^(alpha+1) ≤
          ((sphere G0 (π0 q) rad).card:ℝ)) := by
    cases hrecipe
    have hb : 2≤CongruenceDigits.branching ell := by
      have hh : 1<(3:ℕ)^(3*ell) := one_lt_pow₀ (by decide) (by omega)
      exact hh
    have hh := balanced_actual_all_radius_sphere_bounds lo hi theta alpha
      hlo (hlo.trans horder) hlodd hhodd horder ht0 ht1 ha hb hgrowth m
      (integralPrefixEncoding ell (balancedRatios lo hi theta m).length)
      (SubdivisionStarGraph.qubitLabelPlacement
        (balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
        ell a b invI invJ u v r z hA hB q) rad hrad
    set_option backward.isDefEq.respectTransparency false in
      simpa only [sphere, balancedSubdivision, SubdivisionData.length,
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hh
  have hupper := hcell.1
  constructor
  · exact (exact_star_sphere_power_bounds _ ell a b invI invJ u v r z hA hB
      hu hv hr hz i0 j0 q rad hrad (alpha+1) 0
      (allSphereUpper lo hi (CongruenceDigits.branching ell) alpha)
      (by simp only [zero_mul]; positivity) hupper).2
  · intro hs
    have hlower : allSphereLower lo hi alpha*(rad:ℝ)^(alpha+1) ≤
        ((sphere G0 (π0 q) rad).card:ℝ) := by
      exact hcell.2 hs
    exact (exact_star_sphere_power_bounds _ ell a b invI invJ u v r z hA hB
      hu hv hr hz i0 j0 q rad hrad (alpha+1) (allSphereLower lo hi alpha)
      (allSphereUpper lo hi (CongruenceDigits.branching ell) alpha) hlower hupper).1

end
end FractionalDimension.TannerPhysicalPlacement
