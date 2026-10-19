import InitialGap.PrincipalHyperbolicDifferential

/-! Scalar energy descended to the original principal orbit quotient.
Differentiability is imposed on the actual pullback of the scalar function,
never on a supplied gradient or energy certificate. -/
noncomputable section
open UpperHalfPlane Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalInvariantEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016

/-- The actual quotient scalar pulled back to complex upper-half-plane coordinates. -/
def scalarLift (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℂ) : ℝ :=
  f (principalProjection N (UpperHalfPlane.ofComplex z))

/-- Natural differentiable domain, expressed entirely in terms of the scalar pullback. -/
def DifferentiableScalar (N : ℕ) (f : PrincipalSurface N → ℝ) : Prop :=
  ∀ z : ℍ, DifferentiableAt ℝ (scalarLift N f) (z : ℂ)

/-- Genuine local y²-weighted Euclidean gradient energy. -/
def liftedEnergy (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℍ) : ℝ :=
  cotangentNormSq z (gradientCoordinates (fderiv ℝ (scalarLift N f) (z : ℂ)))

lemma lift_comp_mobius_eventually (N : ℕ) (f : PrincipalSurface N → ℝ)
    (g : CongruenceSubgroup.Gamma N) (z : ℍ) :
    scalarLift N f ∘ complexMobius g.val =ᶠ[𝓝 (z : ℂ)] scalarLift N f := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds z.im_pos] with w hw
  let u : ℍ := ⟨w,hw⟩
  have hu : (u : ℂ) = w := rfl
  change scalarLift N f (complexMobius g.val w) = scalarLift N f w
  rw [← hu, mobius_actual]
  simp only [scalarLift, UpperHalfPlane.ofComplex_apply]
  change f (principalProjection N (g • u)) = f (principalProjection N u)
  rw [principalProjection_smul]

/-- Actual chain rule and orbit invariance give scalar differential covariance. -/
theorem scalar_differential_covariance (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : CongruenceSubgroup.Gamma N) (z : ℍ) :
    fderiv ℝ (scalarLift N f) (z : ℂ) =
      (fderiv ℝ (scalarLift N f) ((g • z : ℍ) : ℂ)).comp
        (mobiusDifferential g.val z) := by
  have ht := hf (g • z)
  have hm := mobius_hasFDerivAt_real g.val (z : ℂ) z.im_pos
  have he : complexMobius g.val (z : ℂ) = ((g • z : ℍ) : ℂ) := mobius_actual g.val z
  rw [← he] at ht
  have hc := ht.hasFDerivAt.comp (z : ℂ) hm
  simpa only [he] using
    (hc.congr_of_eventuallyEq (lift_comp_mobius_eventually N f g z).symm).fderiv

/-- Invariance under the ACTUAL Gamma(N) action, proved for constructed energy. -/
theorem liftedEnergy_invariant (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : CongruenceSubgroup.Gamma N) (z : ℍ) :
    liftedEnergy N f (g • z) = liftedEnergy N f z := by
  unfold liftedEnergy
  rw [scalar_differential_covariance N f hf g z]
  exact (scalar_energy_covariance _ g.val z).symm

/-- Energy density on the ORIGINAL quotient, descended by proved invariance. -/
def energyDensity (N : ℕ) (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) :
    PrincipalSurface N → ℝ :=
  Quotient.lift (liftedEnergy N f) (by
    intro a b hab
    obtain ⟨g,hg⟩ := hab
    rw [← hg]
    exact liftedEnergy_invariant N f hf g b)

/-- Exact agreement with the genuine local geometric energy at every lift. -/
theorem energyDensity_projection (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (z : ℍ) :
    energyDensity N f hf (principalProjection N z) = liftedEnergy N f z := rfl

end InitialGap.PrincipalInvariantEnergy20261016

namespace InitialGap.PrincipalInvariantEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalLocalHomeomorphism20261016
open MeasureTheory

/-- Local geometric energy is nonnegative without any analytic certificate. -/
theorem liftedEnergy_nonneg (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℍ) :
    0 ≤ liftedEnergy N f z :=
  mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)

theorem energyDensity_nonneg (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (q : PrincipalSurface N) :
    0 ≤ energyDensity N f hf q := by
  induction q using Quotient.inductionOn with
  | h z => exact liftedEnergy_nonneg N f z

/-- Exact local energy formula in every actual quotient chart. -/
theorem energyDensity_chart (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (q r : PrincipalSurface N)
    (hr : r ∈ (principalChart N hN q).source) :
    energyDensity N f hf r = liftedEnergy N f (principalChart N hN q r) := by
  rw [← energyDensity_projection N f hf]
  congr 1
  rw [← principalChart_inverse N hN q]
  exact ((principalChart N hN q).left_inv hr).symm

/-- Extended Dirichlet energy integrated against the ORIGINAL canonical measure.
Finiteness and closability are separate theorems, not premises of this definition. -/
def dirichletEnergy (N : ℕ) [NeZero N] (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (energyDensity N f hf q) ∂principalBundleMeasure N

end InitialGap.PrincipalInvariantEnergy20261016

namespace InitialGap.PrincipalInvariantEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016

/-- Actual hyperbolic gradient expressed in every lift of the original quotient. -/
def liftedGradient (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℍ) : ℂ :=
  hyperbolicGradient z (fderiv ℝ (scalarLift N f) (z : ℂ))

/-- This is a genuine intrinsic vector field: every orbit change pushes its
value forward by the actual Möbius differential. -/
theorem liftedGradient_equivariant (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : CongruenceSubgroup.Gamma N) (z : ℍ) :
    mobiusDifferential g.val z (liftedGradient N f z) = liftedGradient N f (g • z) := by
  unfold liftedGradient
  rw [scalar_differential_covariance N f hf g z]
  exact hyperbolicGradient_covariance _ g.val z

/-- The descended density is the squared metric length of the actual gradient. -/
theorem energyDensity_gradient (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (z : ℍ) :
    energyDensity N f hf (principalProjection N z) =
      tangentNormSq z (liftedGradient N f z) :=
  (hyperbolicGradient_normSq z _).symm

end InitialGap.PrincipalInvariantEnergy20261016
