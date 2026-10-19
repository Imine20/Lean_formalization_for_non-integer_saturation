import FractionalDimension.GammaConstructionScales

/-! Numeric balanced recipe and exact ceiling distance on actual physical codes. -/
namespace FractionalDimension.GammaConstructionData
open CarrierGeometry CarrierRouter Subdivision TannerSubdivision KPLocalRows
open Filter
open scoped Classical

/-- Only the concrete numeric recipe; no code, distance or cover assertion is a field. -/
structure Recipe (beta : ℝ) where
  ell : ℕ
  lo : ℕ
  hi : ℕ
  theta : ℝ
  ell_pos : 0 < ell
  lo_ge : 3 ≤ lo
  hi_eq : hi = lo+2
  lo_odd : Odd lo
  hi_odd : Odd hi
  theta_nonneg : 0 ≤ theta
  theta_le_one : theta ≤ 1
  growth : BalancedScales.growth lo hi theta ^ (beta-2) = (CongruenceDigits.branching ell : ℝ)

noncomputable def Recipe.S {beta : ℝ} (R : Recipe beta) (m : ℕ) : SubdivisionData :=
  balancedSubdivision R.lo R.hi R.theta m R.lo_ge
    (R.lo_ge.trans (by have := R.hi_eq; omega)) R.lo_odd R.hi_odd

theorem recipe_nonempty {beta : ℝ} (hb : 2 < beta) : Nonempty (Recipe beta) := by
  obtain ⟨ell,lo,hi,theta,hell,hlo,hhi,hloOdd,hhiOdd,ht0,ht1,hgrowth⟩ :=
    BalancedScales.actual_balanced_parameters hb
  exact ⟨⟨ell,lo,hi,theta,hell,hlo,hhi,hloOdd,hhiOdd,ht0,ht1,hgrowth⟩⟩

theorem Recipe.length_tendsto {beta : ℝ} (R : Recipe beta) :
    Tendsto (fun m => (R.S m).length) atTop atTop := by
  have ho : R.lo ≤ R.hi := by have := R.hi_eq; omega
  exact GammaConstructionScales.balanced_length_tendsto R.lo_ge ho R.lo_odd R.hi_odd

theorem Recipe.group_scale_comparison {beta : ℝ} (R : Recipe beta) (hb : 2 < beta) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ m : ℕ,
      a*((R.S m).length : ℝ)^(beta-2) ≤ (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ) ∧
      (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ) ≤ A*((R.S m).length : ℝ)^(beta-2) := by
  have ho : R.lo ≤ R.hi := by have := R.hi_eq; omega
  exact GammaConstructionScales.balanced_group_scale_comparison R.lo_ge ho R.lo_odd R.hi_odd
    R.ell beta hb R.theta_nonneg R.theta_le_one R.growth

section Distance
variable {n : ℕ} {CA CB : Submodule F2 (Fin n → F2)}
    {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Exact real loss for a genuinely derived ordinary seed ceiling certificate. -/
theorem physical_real_of_seed_ceil (W : LocalRows CA CB)
    (a b : Fin n → G) (invI invJ : Fin n≃Fin n) (c : ℝ)
    (hseed : (TannerSeed.code a b invI invJ W.u W.v W.r W.z
      W.orthogonal_A W.orthogonal_B).DistanceAtLeast ⌈c*(Fintype.card G : ℝ)⌉₊)
    (L : ℕ) (hodd : L % 2 = 1)
    (p : Pauli (Fintype.card (QSite (W.squares a b invI invJ) L)))
    (hp : (subdividedCode a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B L hodd).Logical p) :
    (c/(subdivisionDistanceConstant n : ℝ))*(Fintype.card G : ℝ)*(L : ℝ) ≤ (pauliWeight p : ℝ) := by
  have hn := W.subdivided_distance_transfer a b invI invJ _ hseed L hodd p hp
  have hh : (L : ℝ)*(⌈c*(Fintype.card G : ℝ)⌉₊ : ℝ) ≤
      (subdivisionDistanceConstant n : ℝ)*(pauliWeight p : ℝ) := by exact_mod_cast hn
  have hK : (0 : ℝ) < subdivisionDistanceConstant n := by
    exact_mod_cast (show 0 < subdivisionDistanceConstant n from by
      unfold subdivisionDistanceConstant coneControl; omega)
  calc
    _ = ((L : ℝ)*(c*(Fintype.card G : ℝ)))/(subdivisionDistanceConstant n : ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hK).mpr (by
      simpa only [mul_comm] using
        (mul_le_mul_of_nonneg_left (Nat.le_ceil (c*(Fintype.card G : ℝ))) (Nat.cast_nonneg L)).trans hh)

theorem physical_ceil_of_seed_ceil (W : LocalRows CA CB)
    (a b : Fin n → G) (invI invJ : Fin n≃Fin n) (c : ℝ)
    (hseed : (TannerSeed.code a b invI invJ W.u W.v W.r W.z
      W.orthogonal_A W.orthogonal_B).DistanceAtLeast ⌈c*(Fintype.card G : ℝ)⌉₊)
    (L : ℕ) (hodd : L % 2 = 1) :
    (subdividedCode a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B L hodd).DistanceAtLeast
      ⌈(c/(subdivisionDistanceConstant n : ℝ))*(Fintype.card G : ℝ)*(L : ℝ)⌉₊ := by
  intro p hp
  exact Nat.ceil_le.mpr (physical_real_of_seed_ceil W a b invI invJ c hseed L hodd p hp)

end Distance
end FractionalDimension.GammaConstructionData
