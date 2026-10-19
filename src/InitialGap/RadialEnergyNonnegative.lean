import InitialGap.SphericalEnergy

/-! SOURCE-ONLY endpoint extension. The energy and ODE are the original actual
definitions. Positive lambda reuses the accepted uniqueness theorem; at zero,
energy kills v and derivative-zero monotonicity then kills m. No angular-mean
or multiplier certificate is an input. No compilation is claimed here. -/
noncomputable section
namespace InitialGap.SphericalMultiplier20261016

/-- The original energy is antitone for actual damped radial ODE solutions,
including lambda0. Derivative conditions are required only at positive time. -/
theorem radialEnergy_antitone_of_ode {lam : ℝ} {m v a : ℝ → ℝ}
    (hmcont : ContinuousOn m (Set.Ici 0)) (hvcont : ContinuousOn v (Set.Ici 0))
    (hm : ∀ t, 0<t → HasDerivAt m (v t) t)
    (hv : ∀ t, 0<t → HasDerivAt v (-a t*v t-lam*m t) t)
    (ha : ∀ t, 0<t → 0≤a t) :
    AntitoneOn (radialEnergy lam m v) (Set.Ici 0) := by
  have hcont : ContinuousOn (radialEnergy lam m v) (Set.Ici 0) :=
    (hvcont.pow 2).add (continuousOn_const.mul (hmcont.pow 2))
  have hderiv : ∀ t∈interior (Set.Ici (0:ℝ)),
      HasDerivAt (radialEnergy lam m v) (-2*a t*v t^2) t := by
    intro t ht
    rw [interior_Ici] at ht
    exact radialEnergy_hasDerivAt (hm t ht) (hv t ht)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
  · intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0<t := by simpa only [interior_Ici,Set.mem_Ioi] using ht
    have := ha t ht0
    nlinarith [sq_nonneg (v t)]

/-- Nonnegative-lambda uniqueness retains exactly the original continuity,
actual positive-time ODE, damping, and initial-value hypotheses. -/
theorem radial_ode_zero_of_initial_zero_nonneg {lam : ℝ} (hlam : 0≤lam)
    {m v a : ℝ → ℝ}
    (hmcont : ContinuousOn m (Set.Ici 0)) (hvcont : ContinuousOn v (Set.Ici 0))
    (hm : ∀ t, 0<t → HasDerivAt m (v t) t)
    (hv : ∀ t, 0<t → HasDerivAt v (-a t*v t-lam*m t) t)
    (ha : ∀ t, 0<t → 0≤a t) (hm0 : m 0=0) (hv0 : v 0=0) :
    ∀ t, 0≤t → m t=0 ∧ v t=0 := by
  rcases eq_or_lt_of_le hlam with hzero | hpos
  · have hlam0 : lam=0 := hzero.symm
    subst lam
    have hanti := radialEnergy_antitone_of_ode hmcont hvcont hm hv ha
    have hvzero : ∀ t, 0≤t → v t=0 := by
      intro t ht
      have he := hanti (show (0:ℝ)∈Set.Ici 0 by simp) ht ht
      have he0 : radialEnergy 0 m v 0=0 := by simp [radialEnergy,hv0]
      rw [he0] at he
      dsimp [radialEnergy] at he
      have hvz : v t^2=0 := by nlinarith [sq_nonneg (v t)]
      exact sq_eq_zero_iff.mp hvz
    have hmd : ∀ t∈interior (Set.Ici (0:ℝ)), HasDerivAt m 0 t := by
      intro t ht
      have ht0 : 0<t := by simpa only [interior_Ici,Set.mem_Ioi] using ht
      simpa only [hvzero t ht0.le] using hm t ht0
    have hmono : MonotoneOn m (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hmcont
      · intro t ht
        exact (hmd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        simpa only [(hmd t ht).deriv] using (le_refl (0:ℝ))
    have hmanti : AntitoneOn m (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hmcont
      · intro t ht
        exact (hmd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        simpa only [(hmd t ht).deriv] using (le_refl (0:ℝ))
    intro t ht
    have hlo := hmono (show (0:ℝ)∈Set.Ici 0 by simp) ht ht
    have hhi := hmanti (show (0:ℝ)∈Set.Ici 0 by simp) ht ht
    rw [hm0] at hlo hhi
    exact ⟨le_antisymm hhi hlo,hvzero t ht⟩
  · exact radial_ode_zero_of_initial_zero hpos hmcont hvcont hm hv ha hm0 hv0

end InitialGap.SphericalMultiplier20261016
