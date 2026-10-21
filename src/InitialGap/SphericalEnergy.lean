import InitialGap.AffineRadial

/-! An ODE uniqueness ingredient only. This does not assert that spherical means
of Laplace eigenfunctions satisfy the ODE; that geometric/PDE derivation is open. -/
noncomputable section
namespace InitialGap.SphericalMultiplier20261016

def radialEnergy (lam : ℝ) (m v : ℝ → ℝ) (t : ℝ) : ℝ := v t ^ 2 + lam * m t ^ 2

theorem radialEnergy_hasDerivAt {lam t : ℝ} {m v a : ℝ → ℝ}
    (hm : HasDerivAt m (v t) t)
    (hv : HasDerivAt v (-a t * v t - lam * m t) t) :
    HasDerivAt (radialEnergy lam m v) (-2*a t*v t^2) t := by
  convert (hv.pow 2).add ((hm.pow 2).const_mul lam) using 1 <;>
    first
    | (funext s; rfl)
    | (dsimp [radialEnergy]; ring)

/-- Energy uniqueness accommodates damping singular at zero: derivatives and
nonnegative damping are required only for positive time. -/
theorem radial_ode_zero_of_initial_zero {lam : ℝ} (hlam : 0 < lam)
    {m v a : ℝ → ℝ}
    (hmcont : ContinuousOn m (Set.Ici 0)) (hvcont : ContinuousOn v (Set.Ici 0))
    (hm : ∀ t, 0 < t → HasDerivAt m (v t) t)
    (hv : ∀ t, 0 < t → HasDerivAt v (-a t*v t-lam*m t) t)
    (ha : ∀ t, 0 < t → 0 ≤ a t) (hm0 : m 0 = 0) (hv0 : v 0 = 0) :
    ∀ t, 0 ≤ t → m t = 0 ∧ v t = 0 := by
  have hcont : ContinuousOn (radialEnergy lam m v) (Set.Ici 0) :=
    (hvcont.pow 2).add (continuousOn_const.mul (hmcont.pow 2))
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (radialEnergy lam m v) (-2*a t*v t^2) t := by
    intro t ht
    rw [interior_Ici] at ht
    exact radialEnergy_hasDerivAt (hm t ht) (hv t ht)
  have hanti : AntitoneOn (radialEnergy lam m v) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      have ht0 : 0 < t := by simpa only [interior_Ici, Set.mem_Ioi] using ht
      have := ha t ht0
      nlinarith [sq_nonneg (v t)]
  intro t ht
  have he := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have he0 : radialEnergy lam m v 0 = 0 := by simp [radialEnergy, hm0, hv0]
  rw [he0] at he
  dsimp [radialEnergy] at he
  have hmz : m t ^ 2 = 0 := by nlinarith [sq_nonneg (m t), sq_nonneg (v t)]
  have hvz : v t ^ 2 = 0 := by nlinarith [sq_nonneg (m t), sq_nonneg (v t)]
  exact ⟨sq_eq_zero_iff.mp hmz, sq_eq_zero_iff.mp hvz⟩
end InitialGap.SphericalMultiplier20261016
