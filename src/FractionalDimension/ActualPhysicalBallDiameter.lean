import FractionalDimension.PhysicalSphereParameters
import FractionalDimension.BalancedCarrierCover
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace FractionalDimension.ActualPhysicalBallDiameter
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport
open CliqueBlowupSpheres
attribute [local instance] Classical.propDecidable
noncomputable section

/-- At every positive integer radius the actual projection-clique ball is
exactly the complete preimage of the base ball, including its root fiber. -/
theorem projection_ball_eq_preimage {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C) (hπ : Function.Surjective π)
    (hG : G.Connected) (q : V) (R : ℕ) (hR : 1 ≤ R) :
    ball (cliqueBlowup G π) q R = Finset.univ.filter (fun w => π w ∈ ball G (π q) R) := by
  ext w
  simp only [mem_ball, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := cliqueBlowup_dist_bounds π hπ hG q w
  exact ⟨fun hw => h.1.trans hw, fun hw => h.2.trans (max_le hR hw)⟩

theorem projection_ball_card_bounds {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C) (hπ : Function.Surjective π)
    (hG : G.Connected) (q : V) (R ν : ℕ) (hR : 1 ≤ R)
    (hν : ∀ c, (Finset.univ.filter (fun w => π w=c)).card ≤ ν) :
    (ball G (π q) R).card ≤ (ball (cliqueBlowup G π) q R).card ∧
      (ball (cliqueBlowup G π) q R).card ≤ ν*(ball G (π q) R).card := by
  have heq := projection_ball_eq_preimage G π hπ hG q R hR
  have himage : (ball (cliqueBlowup G π) q R).image π = ball G (π q) R := by
    ext c
    constructor
    · intro hc
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
      rw [heq] at hw
      exact (Finset.mem_filter.mp hw).2
    · intro hc
      obtain ⟨w,rfl⟩ := hπ c
      exact Finset.mem_image.mpr ⟨w,by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩
  constructor
  · rw [← himage]
    exact Finset.card_image_le
  · rw [heq]
    have hf := Finset.sum_card_fiberwise_eq_card_filter Finset.univ (ball G (π q) R) π
    rw [← hf]
    calc
      _ ≤ ∑ _c ∈ ball G (π q) R, ν := Finset.sum_le_sum (fun c _ => hν c)
      _ = _ := by simp [mul_comm]

section Actual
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

theorem actual_star_ball_card_bounds
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)
    (q : Fin (Fintype.card (QSite C0 S.length))) (rad : ℕ) (hrad : 1≤rad) :
    (carrierBall (integralPrefixEncoding ell S.ratios.length) (π0 q) rad).card ≤
        (ball (P0).graph q rad).card ∧
      (ball (P0).graph q rad).card ≤ ν0*
        (carrierBall (integralPrefixEncoding ell S.ratios.length) (π0 q) rad).card := by
  have hπ := TannerPhysicalPlacement.exact_physicalFinitePlacement_surjective
    S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0
  rw [SubdivisionStarGraph.starPresentation_graph S ell a b invI invJ u v r z hA hB hu hv hr hz]
  exact projection_ball_card_bounds G0 π0 hπ
    (cellGraph_connected S (integralPrefixEncoding ell S.ratios.length)) q rad ν0 hrad
    (fun c => by
      convert TannerPhysicalPlacement.actual_star_projection_fiber_card_le
        S ell a b invI invJ u v r z hA hB hu hv hr hz c using 1
      apply congrArg Finset.card
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Iff.rfl)

/-- This is the same physical graph as the code's actual star presentation.
No metric, diameter, connectedness or projection certificate is an input. -/
theorem actual_star_connected_diameter
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J) :
    (P0).graph.Connected ∧ S.length-1 ≤ (P0).graph.diam ∧
      (P0).graph.diam ≤ 5*S.length := by
  have hπ := TannerPhysicalPlacement.exact_physicalFinitePlacement_surjective
    S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0
  have hG := cellGraph_connected S (integralPrefixEncoding ell S.ratios.length)
  have hgraph := SubdivisionStarGraph.starPresentation_graph S ell a b invI invJ u v r z hA hB hu hv hr hz
  have hconn : (P0).graph.Connected := by rw [hgraph]; exact cliqueBlowup_connected π0 hπ hG
  haveI := hconn.nonempty
  have hfinite : (P0).graph.ediam ≠ ⊤ := ((P0).graph.connected_iff_ediam_ne_top).mp hconn
  have hmetric (q w : Fin (Fintype.card (QSite C0 S.length))) :
      (G0).dist (π0 q) (π0 w) ≤ (P0).graph.dist q w ∧
      (P0).graph.dist q w ≤ max 1 ((G0).dist (π0 q) (π0 w)) := by
    rw [hgraph]; exact cliqueBlowup_dist_bounds π0 hπ hG q w
  refine ⟨hconn,?_,?_⟩
  · let first : Cell (IntegralSheet ell S) S.length := ⟨1,⟨0,S.length_pos⟩,⟨0,S.length_pos⟩⟩
    let last : Cell (IntegralSheet ell S) S.length := ⟨1,⟨S.length-1,Nat.sub_lt S.length_pos (by decide)⟩,⟨0,S.length_pos⟩⟩
    obtain ⟨q,hq⟩ := hπ first
    obtain ⟨w,hw⟩ := hπ last
    have hcoord := reachable_distance_coordinate_bound (hG first last)
    have hlower : S.length-1 ≤ (G0).dist first last := by
      have hx : last.x.val ≤ first.x.val+(G0).dist first last := hcoord.2.1
      change S.length-1 ≤ 0+(G0).dist first last at hx
      simpa only [Nat.zero_add] using hx
    change π0 q=first at hq
    change π0 w=last at hw
    have hp := (hmetric q w).1
    rw [hq,hw] at hp
    exact hlower.trans (hp.trans ((P0).graph.dist_le_diam hfinite))
  · obtain ⟨q,w,heq⟩ := (P0).graph.exists_dist_eq_diam
    rw [← heq]
    exact (hmetric q w).2.trans (max_le (by have := S.length_pos; omega)
      (cellGraph_distance_le_five_side S (integralPrefixEncoding ell S.ratios.length) _ _))
end Actual

/-- Nonempty balanced recipes have actual side at least three. -/
theorem balanced_side_three_le {lo hi : ℕ} {theta : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (m : ℕ) (hm : 1≤m) :
    3 ≤ (balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd).length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  change 3 ≤ (balancedRatios lo hi theta (k+1)).prod
  rw [balancedRatios_prod,BalancedScales.scale_succ]
  have hp := BalancedScales.scale_pos (by omega : 0<lo) (by omega : 0<hi) theta k
  have hf : 3≤BalancedScales.factor lo hi theta k := by
    unfold BalancedScales.factor; split_ifs <;> omega
  nlinarith

/-- The constants are selected BEFORE every subdivision depth, occurrence map,
physical qubit and radius. All balanced count and actual fiber obligations
are proved internally. The lower radius range is the actual graph diameter. -/
theorem balanced_actual_star_ball_diameter_constants
    {I J U V R ZLoc : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
    (ell : ℕ) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)
    {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ)) :
    ∃ cb Cb : ℝ, 0<cb ∧ 0<Cb ∧ ∀ m : ℕ,
      let S := balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
      ∀ [DecidableEq (IntegralSheet ell S)] (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S),
      let P := SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
      P.graph.Connected ∧ S.length-1≤P.graph.diam ∧ P.graph.diam≤5*S.length ∧
      (1≤m → (S.length:ℝ)/2≤(P.graph.diam:ℝ)) ∧
      ∀ (q : Fin (Fintype.card (QSite (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) S.length))) (rad : ℕ), 1≤rad →
        ((ball P.graph q rad).card:ℝ) ≤ Cb*(rad:ℝ)^(alpha+2) ∧
        (rad≤P.graph.diam → cb*(rad:ℝ)^(alpha+2) ≤ ((ball P.graph q rad).card:ℝ)) := by
  obtain ⟨l,U0,hl,hU,hcompare⟩ := balanced_fine_count_comparison
    (by omega : 0<lo) (by omega : 0<hi) horder ht0 ht1 ha
    (CongruenceDigits.branching ell) hgrowth
  let c0 := min (1/(6:ℝ)^(alpha+2)) (l/(16*(6*(hi:ℝ))^alpha))
  let C0 := (1+9*(CongruenceDigits.branching ell:ℝ)^(4*hi+4))*U0
  let ν := 8*Fintype.card I*Fintype.card J*Fintype.card U*
    Fintype.card V*Fintype.card R*Fintype.card ZLoc
  have hhiPos : 0<hi := by omega
  have hc0 : 0<c0 := by dsimp [c0]; apply lt_min <;> positivity
  have hC0 : 0<C0 := by dsimp [C0]; positivity
  have hν : 0<ν := by
    simpa only [ν,TannerPhysicalPlacement.physicalFiberBound] using
      TannerPhysicalPlacement.physicalFiberBound_pos u v r z hu hv hr hz i0 j0
  refine ⟨c0/(5:ℝ)^(alpha+2),(ν:ℝ)*C0,by positivity,by positivity,?_⟩
  intro m S inst a b P
  have hdiam := actual_star_connected_diameter S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0
  refine ⟨hdiam.1,hdiam.2.1,hdiam.2.2,?_,?_⟩
  · intro hm
    have hL := balanced_side_three_le (theta:=theta) hlo horder hlodd hhodd m hm
    have hd : S.length-1≤P.graph.diam := hdiam.2.1
    have hsub : (S.length:ℝ) ≤ (P.graph.diam:ℝ)+1 := by
      exact_mod_cast (show S.length≤P.graph.diam+1 by omega)
    have hLr : (3:ℝ)≤S.length := by exact_mod_cast hL
    linarith
  · intro q rad hrad
    have hf := actual_star_ball_card_bounds S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0 q rad hrad
    have hlen : S.ratios.length=m := by simp only [S,balancedSubdivision,balancedRatios,List.length_ofFn]
    have hupper (j : ℕ) (hj : j∈S.ratios) : j≤hi := by
      change j∈List.ofFn (fun i : Fin m => BalancedScales.factor lo hi theta i.val) at hj
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
      unfold BalancedScales.factor; split_ifs <;> omega
    have hb : 1≤CongruenceDigits.branching ell := by
      unfold CongruenceDigits.branching
      exact Nat.succ_le_iff.mpr (pow_pos (by decide) _)
    have hscaleL (k : ℕ) (hk : k≤S.ratios.length) :
        l*(suffixScale S.ratios k:ℝ)^alpha ≤ (CongruenceDigits.branching ell:ℝ)^(S.ratios.length-k) := by
      rw [hlen]
      change l*(suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha ≤
        (CongruenceDigits.branching ell:ℝ)^(m-k)
      exact (hcompare m k (by simpa only [hlen] using hk)).1
    have hscaleU (k : ℕ) (hk : k≤S.ratios.length) :
        (CongruenceDigits.branching ell:ℝ)^(S.ratios.length-k) ≤ U0*(suffixScale S.ratios k:ℝ)^alpha := by
      rw [hlen]
      change (CongruenceDigits.branching ell:ℝ)^(m-k) ≤
        U0*(suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha
      exact (hcompare m k (by simpa only [hlen] using hk)).2
    constructor
    · have hg := carrierBall_power_upper S (integralPrefixEncoding ell S.ratios.length)
        hi hb hupper alpha U0 ha hU hscaleU
        (SubdivisionStarGraph.qubitLabelPlacement S ell a b invI invJ u v r z hA hB q) rad hrad
      have hfr : ((ball P.graph q rad).card:ℝ) ≤ (ν:ℝ)*
          ((carrierBall (integralPrefixEncoding ell S.ratios.length)
            (SubdivisionStarGraph.qubitLabelPlacement S ell a b invI invJ u v r z hA hB q) rad).card:ℝ) := by
        exact_mod_cast hf.2
      exact hfr.trans (by simpa only [C0,mul_assoc] using mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg ν))
    · intro hradD
      have hbound : rad≤5*S.length := hradD.trans hdiam.2.2
      have hg := carrierBall_lower_through_diameter S (integralPrefixEncoding ell S.ratios.length)
        (alpha+2) c0 (by linarith) hc0
        (fun w t ht htL => carrierBall_power_lower S (integralPrefixEncoding ell S.ratios.length)
          hi (by omega) hupper alpha l ha hl hscaleL w t ht htL)
        (SubdivisionStarGraph.qubitLabelPlacement S ell a b invI invJ u v r z hA hB q) rad hrad hbound
      exact hg.trans (by exact_mod_cast hf.1)
/-- Every beta>2 selects the actual original-group physical geometry and
positive uniform ball constants before every depth, occurrence map and point. -/
theorem physical_star_ball_diameter_parameters_exists
    {I J U V R ZLoc : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
    {beta : ℝ} (hb : 2<beta)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J) :
    ∃ ell lo hi : ℕ, ∃ theta cb Cb : ℝ,
      0<ell ∧ 3≤lo ∧ hi=lo+2 ∧ Odd lo ∧ Odd hi ∧
      0≤theta ∧ theta≤1 ∧
      BalancedScales.growth lo hi theta ^ (beta-2)=(CongruenceDigits.branching ell:ℝ) ∧
      0<cb ∧ 0<Cb ∧
      ∀ (S : SubdivisionData) (m : ℕ), S.ratios=balancedRatios lo hi theta m →
        ∀ [DecidableEq (IntegralSheet ell S)]
          (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S),
        let P := SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
        P.graph.Connected ∧ S.length-1≤P.graph.diam ∧ P.graph.diam≤5*S.length ∧
        (1≤m → (S.length:ℝ)/2≤(P.graph.diam:ℝ)) ∧
        ∀ (q : Fin (Fintype.card (QSite (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) S.length)))
          (rad : ℕ), 1≤rad →
          ((ball P.graph q rad).card:ℝ) ≤ Cb*(rad:ℝ)^beta ∧
          (rad≤P.graph.diam → cb*(rad:ℝ)^beta ≤ ((ball P.graph q rad).card:ℝ)) := by
  obtain ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth⟩ :=
    BalancedScales.actual_balanced_parameters hb
  have horder : lo≤hi := by omega
  obtain ⟨cb,Cb,hcb,hCb,hall⟩ := balanced_actual_star_ball_diameter_constants
    ell invI invJ u v r z hA hB hu hv hr hz i0 j0 hlo horder hlodd hhodd
    ht0 ht1 (by linarith : 0≤beta-2) hgrowth
  refine ⟨ell,lo,hi,theta,cb,Cb,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth,hcb,hCb,?_⟩
  intro S m hratios inst a b
  have heq : S=balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd :=
    TannerPhysicalPlacement.subdivisionData_eq_of_ratios hratios
  subst S
  have h := hall m a b
  simpa only [show (beta-2)+2=beta by ring] using h

end
end FractionalDimension.ActualPhysicalBallDiameter
