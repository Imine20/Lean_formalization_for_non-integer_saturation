import FractionalDimension.PhysicalBalancedStarSpheres
import FractionalDimension.BalancedParameters

/-!
# Uniform sphere constants for the actual physical star construction

The local named matrices are fixed honest orthogonal full-support rows.  No
spectral expansion, seed distance, homology, graph, metric, fiber or sphere
certificate is assumed.  The parameter choice precedes every family index,
original group-valued occurrence map, physical qubit and integer radius.
-/

namespace FractionalDimension.TannerPhysicalPlacement
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport
open CliqueBlowupSpheres
noncomputable section

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The already proved actual physical cell-fiber bound. -/
def physicalFiberBound : ℕ := 8*Fintype.card I*Fintype.card J*Fintype.card U*
  Fintype.card V*Fintype.card R*Fintype.card ZLoc

omit [DecidableEq I] [DecidableEq J] in
theorem physicalFiberBound_pos
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J) :
    0 < physicalFiberBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc) := by
  obtain ⟨ui,_⟩ := hu i0
  obtain ⟨vi,_⟩ := hv j0
  obtain ⟨ri,_⟩ := hr i0
  obtain ⟨zi,_⟩ := hz j0
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i0⟩
  have hJ : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j0⟩
  have hU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨ui⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨vi⟩
  have hR : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨ri⟩
  have hZ : 0 < Fintype.card ZLoc := Fintype.card_pos_iff.mpr ⟨zi⟩
  unfold physicalFiberBound
  positivity

section Fixed
variable (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
  (invI : I≃I) (invJ : J≃J)
  (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
  (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C0" => TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
local notation "P0" => SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
local notation "ν0" => physicalFiberBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc)

/-- The manuscript's quarter-side physical sphere statement, including its
actual global upper constant and with no finite-prefix premise. -/
theorem balanced_actual_star_quarter_sphere_bounds
    {lo hi : ℕ} {theta alpha : ℝ} (hell : 0<ell)
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0<alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (m : ℕ)
    (hrecipe : S=balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)
    (q : Fin (Fintype.card (QSite C0 S.length))) (rad : ℕ)
    (hrad : 1≤rad) (hquarter : rad≤S.length/4) :
    allSphereLower lo hi alpha*(rad:ℝ)^(alpha+1) ≤ ((sphere (P0).graph q rad).card:ℝ) ∧
      ((sphere (P0).graph q rad).card:ℝ) ≤
        (ν0:ℝ)*(allSphereUpper lo hi (CongruenceDigits.branching ell) alpha+1)*(rad:ℝ)^(alpha+1) := by
  have hbound := balanced_actual_star_sphere_bounds S ell a b invI invJ u v r z hA hB
    hell hlo horder hlodd hhodd ht0 ht1 ha hgrowth m hrecipe hu hv hr hz i0 j0 q rad hrad
  have hL : 3≤S.length := by omega
  refine ⟨hbound.2 (hquarter.trans (quarter_side_le_half S.length hL)),?_⟩
  simpa only [physicalFiberBound, Nat.cast_mul, Nat.cast_ofNat] using hbound.1

end Fixed

/-- Equal ratio lists give literally the same subdivision data; the other
structure fields are proofs. This introduces no relaxed geometry recipe. -/
theorem subdivisionData_eq_of_ratios {S T : SubdivisionData} (h : S.ratios=T.ratios) : S=T := by
  cases S
  cases T
  cases h
  rfl

/-- Every beta>2 admits uniform positive sphere constants for the actual
physical star graph built from any fixed honest local rows.  All maps still
act on the genuine original IntegralSheet group. This is a geometry theorem,
not an assertion of a good quantum seed or ordinary-distance lower bound. -/
theorem physical_star_sphere_parameters_exists {beta : ℝ} (hb : 2<beta)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J) :
    ∃ ell lo hi : ℕ, ∃ theta cs Cs : ℝ,
      0<ell ∧ 3≤lo ∧ hi=lo+2 ∧ Odd lo ∧ Odd hi ∧
      0≤theta ∧ theta≤1 ∧
      BalancedScales.growth lo hi theta ^ (beta-2)=(CongruenceDigits.branching ell:ℝ) ∧
      0<cs ∧ 0<Cs ∧
      ∀ (S : SubdivisionData) (m : ℕ), S.ratios=balancedRatios lo hi theta m →
        ∀ [DecidableEq (IntegralSheet ell S)]
          (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
          (q : Fin (Fintype.card (QSite (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) S.length)))
          (rad : ℕ), 1≤rad →
          let P := SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
          ((sphere P.graph q rad).card:ℝ) ≤ Cs*(rad:ℝ)^(beta-1) ∧
          (rad≤(S.length-1)/2 → cs*(rad:ℝ)^(beta-1) ≤ ((sphere P.graph q rad).card:ℝ)) ∧
          (rad≤S.length/4 → cs*(rad:ℝ)^(beta-1) ≤ ((sphere P.graph q rad).card:ℝ) ∧
            ((sphere P.graph q rad).card:ℝ) ≤ Cs*(rad:ℝ)^(beta-1)) := by
  obtain ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth⟩ :=
    BalancedScales.actual_balanced_parameters hb
  let cs := allSphereLower lo hi (beta-2)
  let ν := physicalFiberBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc)
  let Cs := (ν:ℝ)*(allSphereUpper lo hi (CongruenceDigits.branching ell) (beta-2)+1)
  have horder : lo≤hi := by omega
  have ha : 0<beta-2 := by linarith
  have hbpos : 0<CongruenceDigits.branching ell := by
    unfold CongruenceDigits.branching
    positivity
  obtain ⟨hcs,hCs0⟩ := allSphere_constants_pos lo hi (CongruenceDigits.branching ell)
    (beta-2) (by omega) (by omega) hbpos
  have hν : 0<(ν:ℝ) := by exact_mod_cast physicalFiberBound_pos u v r z hu hv hr hz i0 j0
  have hCs : 0<Cs := mul_pos hν (by linarith)
  have he : (beta-2)+1=beta-1 := by ring
  refine ⟨ell,lo,hi,theta,cs,Cs,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth,hcs,hCs,?_⟩
  intro S m hratios _ a b q rad hrad
  have hrecipe : S=balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd :=
    subdivisionData_eq_of_ratios hratios
  have hbound := balanced_actual_star_sphere_bounds S ell a b invI invJ u v r z hA hB
    hell hlo horder hlodd hhodd ht0 ht1 ha hgrowth m hrecipe hu hv hr hz i0 j0 q rad hrad
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [Cs,ν,physicalFiberBound,he,Nat.cast_mul,Nat.cast_ofNat] using hbound.1
  · intro hs
    simpa only [cs,he] using hbound.2 hs
  · intro hquarter
    have h := balanced_actual_star_quarter_sphere_bounds S ell a b invI invJ u v r z hA hB
      hell hlo horder hlodd hhodd ht0 ht1 ha hgrowth m hrecipe hu hv hr hz i0 j0 q rad hrad hquarter
    simpa only [cs,Cs,ν,physicalFiberBound,he,Nat.cast_mul,Nat.cast_ofNat] using h

end
end FractionalDimension.TannerPhysicalPlacement