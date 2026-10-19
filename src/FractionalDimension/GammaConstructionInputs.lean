import FractionalDimension.GammaConstructionData
import FractionalDimension.TannerSubdivisionUpper

/-! All concrete construction fields on the actual balanced original Gamma code. -/
namespace FractionalDimension.GammaConstructionInputs
open GammaConstructionData CarrierGeometry CarrierRouter Subdivision KPLocalRows
open TannerSubdivision KPConstructionRows
open Filter
open scoped Classical
set_option maxHeartbeats 1600000

/-- Every field is filled from the actual balanced recipe, same local bases and
proved ordinary seed bound. This helper's seed theorem is discharged by genuine
spectral availability in GammaPhysicalConstruction; no geometric/coding
conclusion is a new record field or an unproved construction premise. -/
theorem assemble {beta : ℝ} (hb : 2 < beta) (R : Recipe beta)
    (D : ℕ) (W : Witness D)
    (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
    (invI invJ : Fin (1024*D)≃Fin (1024*D))
    (c : ℝ) (hc : 0 < c)
    (hseed : ∀ m : ℕ, (TannerSeed.code (a m) (b m) invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B).DistanceAtLeast
        ⌈c*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)⌉₊) :
    ∃ construction : ConstructionInputs (ConcreteFamily.actualFamily R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B) beta,
      construction.distance = fun m =>
        ⌈(c/(subdivisionDistanceConstant (1024*D) : ℝ))*
          (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊ := by
  let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
  let K : ℕ := subdivisionDistanceConstant (1024*D)
  let delta : ℝ := c/K
  have hK : (0 : ℝ) < K := by
    exact_mod_cast (show 0 < K from by unfold K subdivisionDistanceConstant coneControl; omega)
  have hdelta : 0 < delta := div_pos hc hK
  let dist : ℕ → ℕ := fun m => ⌈delta*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊
  let i0 : Fin (1024*D) := ⟨0,by have := W.positive; omega⟩
  let nu : ℕ := 8*Fintype.card (Fin (1024*D))*Fintype.card (Fin (1024*D))*
    Fintype.card (Fin (Module.finrank F2 W.CA))*Fintype.card (Fin (Module.finrank F2 W.CB))*
    Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CA)))*
    Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CB)))
  have hnu : (0 : ℝ) < nu := by
    have hD : 0 < D := by have := W.positive; omega
    dsimp only [nu]
    simp only [Fintype.card_fin,W.dimension_A,W.dimension_B,W.dual_dimension_A,W.dual_dimension_B]
    positivity
  have hcard (m : ℕ) :
      Fintype.card (IntegralSheet R.ell (R.S m))*(R.S m).length^2 ≤ C.n m ∧
      C.n m ≤ nu*Fintype.card (IntegralSheet R.ell (R.S m))*(R.S m).length^2 :=
    ConcreteFamily.actualFamily_n_card_bounds R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0 m
  have hLn (m : ℕ) : (R.S m).length ≤ C.n m := by
    have hM : 0 < Fintype.card (IntegralSheet R.ell (R.S m)) := Fintype.card_pos
    have hL := (R.S m).length_pos
    have hh : (R.S m).length ≤ Fintype.card (IntegralSheet R.ell (R.S m))*(R.S m).length^2 := by nlinarith
    exact hh.trans (hcard m).1
  have hn : Tendsto C.n atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [R.length_tendsto.eventually (eventually_ge_atTop N)] with m hm
    exact hm.trans (hLn m)
  have hcert (m : ℕ) : (C.code m).DistanceAtLeast (dist m) :=
    physical_ceil_of_seed_ceil W.rows (a m) (b m) invI invJ c (hseed m)
      (R.S m).length (SubdivisionStarGraph.length_mod_two (R.S m))
  have hlogical (m : ℕ) : (C.code m).HasLogical :=
    W.physical_hasLogical (a m) (b m) invI invJ (R.S m).length
      (SubdivisionStarGraph.length_mod_two (R.S m))
  obtain ⟨a0,A0,ha0,hA0,hcomp⟩ := R.group_scale_comparison hb
  have hLp (m : ℕ) : (0 : ℝ) < (R.S m).length := by exact_mod_cast (R.S m).length_pos
  have hnscale (m : ℕ) : (C.n m : ℝ) ≤ ((nu : ℝ)*A0)*((R.S m).length : ℝ)^beta := by
    have hh : (C.n m : ℝ) ≤ (nu : ℝ)*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)^2 := by
      exact_mod_cast (hcard m).2
    exact hh.trans (ConstructionScales.group_count_size_scale _ _ beta A0 nu (hLp m) hnu.le (hcomp m).2)
  have hdscale (m : ℕ) : (delta*a0)*((R.S m).length : ℝ)^(beta-1) ≤ (dist m : ℝ) := by
    exact (ConstructionScales.group_count_distance_scale _ _ beta a0 delta (hLp m) hdelta.le (hcomp m).1).trans (Nat.le_ceil _)
  obtain ⟨lower,hlower,hdlower⟩ := ConstructionScales.eventual_distance_lower_from_size_scale
    C.n dist (fun m => ((R.S m).length : ℝ)) beta (delta*a0) ((nu : ℝ)*A0)
    (by linarith) (mul_pos hdelta ha0) (mul_pos hnu hA0)
    (Eventually.of_forall hLp) (Eventually.of_forall hnscale) (Eventually.of_forall hdscale)
  have ho : R.lo ≤ R.hi := by have := R.hi_eq; omega
  let P := ConcreteFamily.specifiedPresentation R.S R.ell a b invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    R.lo_ge ho R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one (show 0 ≤ beta-2 by linarith)
    R.growth rfl W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0
  have hcover : UniformCover C.n (presentationGraphs P) beta := by
    simpa only [sub_add_cancel] using ConcreteFamily.specified_uniformCover R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      R.lo_ge ho R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one (show 0 ≤ beta-2 by linarith)
      R.growth rfl W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0
  refine ⟨
    { beta_gt_two := hb
      size_tends_to_infinity := hn
      distance := dist
      has_logical := hlogical
      distance_certified := hcert
      distance_lower := ⟨lower,hlower,hdlower⟩
      specified := P
      specified_cover := hcover },rfl⟩

end FractionalDimension.GammaConstructionInputs
