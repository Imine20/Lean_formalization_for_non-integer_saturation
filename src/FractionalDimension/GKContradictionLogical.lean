import FractionalDimension.GKContradictionNorm
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Positive norm in every actual nontrivial pure-X coset, for the exact
supplied-row code. The local minima are obtained by the joint selection proof. -/
theorem contradiction_pureX_coset_norm
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2) (hcancel : alpha ≤ rho/2)
    (hla : la^2 ≤ 4*Delta) (hlb : lb^2 ≤ 4*Delta)
    (halphaSmall : 1024*alpha ≤ rho^2) (hdegree : 4096 ≤ alpha^2*rho^2*Delta)
    (w : Face G I J → F2)
    (hw : (code a b p q u v r z hA hB).Logical (faceVector w,0)) :
    ∃ d : GlobalData G I J,
      d.InCoset a b p q CA CB (code a b p q u v r z hA hB) w ∧
      (code a b p q u v r z hA hB).Logical (faceVector (d.word a b p q),0) ∧
      alpha*rho/2*Fintype.card G < (d.norm : ℝ) ∧
      rho*Delta/2*(d.norm : ℝ) ≤ (pauliWeight (faceVector w,0) : ℝ) := by
  classical
  obtain ⟨d,hd,hlogical,hmin,hm00,hm11,hm10,hm01,hweight⟩ :=
    global_select_simultaneous_minimum a b p q u v r z hA hB CA CB hu hv hr hz rho Delta H w hw
  have hne : d.word a b p q ≠ 0 := by
    intro he
    apply hlogical.2
    rw [he]
    change (0 : Pauli _) ∈ _
    exact Submodule.zero_mem _
  refine ⟨d,hd,hlogical,?_,hweight⟩
  apply contradiction_joint_norm_lower a b p q CA CB rho Delta H alpha la lb C halpha hα hcancel
    hla hlb halphaSmall hdegree d hd.1 _ _ hm10 hm01 hne
  · simpa only [global_cross_view00] using hm00
  · simpa only [global_cross_view11 a b p q CA CB d hd.1] using hm11

/-- Conditional linear ordinary weight for every actual pure-X logical.
For fixed degree the coefficient of |G|*Delta^2 is strictly positive. -/
theorem contradiction_pureX_weight
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (alpha la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (halpha : 0 < alpha) (hα : alpha ≤ 1/2) (hcancel : alpha ≤ rho/2)
    (hla : la^2 ≤ 4*Delta) (hlb : lb^2 ≤ 4*Delta)
    (halphaSmall : 1024*alpha ≤ rho^2) (hdegree : 4096 ≤ alpha^2*rho^2*Delta)
    (w : Face G I J → F2)
    (hw : (code a b p q u v r z hA hB).Logical (faceVector w,0)) :
    alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2) <
      (pauliWeight (faceVector w,0) : ℝ) := by
  obtain ⟨d,hd,hlogical,hn,hweight⟩ := contradiction_pureX_coset_norm a b p q u v r z hA hB
    CA CB hu hv hr hz rho Delta H alpha la lb C halpha hα hcancel hla hlb halphaSmall hdegree w hw
  have hD : (0 : ℝ) < Delta := by exact_mod_cast H.degree_pos
  have hrho := H.rho_pos
  have hp : 0 < rho*Delta/2 := by positivity
  have hh := mul_lt_mul_of_pos_left hn hp
  have he : rho*Delta/2*(alpha*rho/2*Fintype.card G) =
      alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2) := by
    field_simp
    <;> ring
  rw [he] at hh
  exact hh.trans_le hweight
end

/-- Scalar feasibility, separate from all graph and code existence questions. -/
theorem contradiction_feasible_alpha (rho : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1) :
    let alpha := rho^2/1024
    0 < alpha ∧ alpha ≤ 1/2 ∧ alpha ≤ rho/2 ∧ 1024*alpha ≤ rho^2 ∧
      ∃ D : ℕ, 0 < D ∧ 4096 ≤ alpha^2*rho^2*(D : ℝ) := by
  intro alpha
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hs : rho^2 ≤ rho := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hh : alpha ≤ rho/2 := by dsimp [alpha]; nlinarith
  refine ⟨ha, ?_, hh, ?_, ?_⟩
  · dsimp [alpha]; nlinarith
  · dsimp [alpha]; ring_nf; rfl
  · have hp : 0 < alpha^2*rho^2 := by positivity
    obtain ⟨D,hD⟩ := exists_nat_gt (4096/(alpha^2*rho^2) + 1)
    have hdiv : 0 < 4096/(alpha^2*rho^2) := by positivity
    have hDpos : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
    refine ⟨D,hDpos,?_⟩
    have hmul := (div_lt_iff₀ hp).mp (show 4096/(alpha^2*rho^2) < D by linarith)
    nlinarith
end FractionalDimension.GKDistance
