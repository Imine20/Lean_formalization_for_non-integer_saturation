import InitialGap.PrincipalDeckMeasure
import InitialGap.PrincipalIntegralSheetEnergy
import InitialGap.PrincipalCompactEnergy

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ENNReal
namespace InitialGap.PrincipalDeckEnergy20261016
open AnalyticDensity20261016 PrincipalDeckMeasure20261016
open PrincipalHyperbolicDifferential20261016 PrincipalInvariantEnergy20261016 PrincipalSmoothAtlas20261016
open PrincipalIntegralSheetEnergy20261016 PrincipalCompactEnergy20261016

/-- The actual inverse deck pullback, with the SAME orientation as the Lp representation. -/
def deckScalar (N : ℕ) (g : IntegralGroup) (f : PrincipalSurface N → ℝ) :
    PrincipalSurface N → ℝ := fun q => f (deckMap N g⁻¹ q)

/-- Near any upper-half-plane point, the actual quotient pullback is the actual sheet lift. -/
theorem scalarLift_deck_eventually (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (z : ℍ) :
    scalarLift N (deckScalar N g f) =ᶠ[𝓝 (z : ℂ)] integralSheetLift N f g := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds z.im_pos] with w hw
  let u : ℍ := ⟨w,hw⟩
  have hu : (u : ℂ) = w := rfl
  change f (deckMap N g⁻¹ (principalProjection N (UpperHalfPlane.ofComplex w))) =
    f (principalProjection N (UpperHalfPlane.ofComplex (complexMobius g⁻¹ w)))
  rw [← hu,mobius_actual]
  simp only [UpperHalfPlane.ofComplex_apply]
  rw [deckMap_projection]

theorem deckScalar_hasFDerivAt (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) (z : ℍ) :
    HasFDerivAt (scalarLift N (deckScalar N g f))
      ((fderiv ℝ (scalarLift N f) ((g⁻¹ • z : ℍ) : ℂ)).comp
        (mobiusDifferential g⁻¹ (z : ℂ))) (z : ℂ) :=
  (integralSheetLift_hasFDerivAt N f hf g z).congr_of_eventuallyEq
    (scalarLift_deck_eventually N g f z)

theorem deckScalar_differentiable (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) :
    DifferentiableScalar N (deckScalar N g f) :=
  fun z => (deckScalar_hasFDerivAt N g f hf z).differentiableAt

/-- Genuine smoothness is preserved by actual integral deck pullback. -/
theorem deckScalar_smooth (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) :
    SmoothScalar N (deckScalar N g f) := by
  intro z
  have ht := hf (g⁻¹ • z)
  rw [← mobius_actual g⁻¹ z] at ht
  exact (ht.comp (z : ℂ)
    ((complexMobius_contDiffAt g⁻¹ (z : ℂ) z.im_pos).restrict_scalars ℝ)).congr_of_eventuallyEq
      (scalarLift_deck_eventually N g f z)

/-- The actual ORIGINAL density is covariant, without an energy-invariance premise. -/
theorem deckScalar_energyDensity (N : ℕ) (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) (q : PrincipalSurface N) :
    energyDensity N (deckScalar N g f) (deckScalar_differentiable N g f hf) q =
      energyDensity N f hf (deckMap N g⁻¹ q) := by
  induction q using Quotient.inductionOn with
  | h z =>
      change energyDensity N (deckScalar N g f) (deckScalar_differentiable N g f hf)
        (principalProjection N z) = energyDensity N f hf (deckMap N g⁻¹ (principalProjection N z))
      rw [deckMap_projection,energyDensity_projection,energyDensity_projection]
      unfold liftedEnergy
      rw [(deckScalar_hasFDerivAt N g f hf z).fderiv]
      exact scalar_energy_covariance _ g⁻¹ z

/-- Extended ORIGINAL Dirichlet energy is exactly preserved, even if infinite. -/
theorem deckScalar_dirichletEnergy (N : ℕ) [NeZero N] (g : IntegralGroup)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) :
    dirichletEnergy N (deckScalar N g f) (deckScalar_differentiable N g f hf.differentiable) =
      dirichletEnergy N f hf.differentiable := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  unfold dirichletEnergy
  calc
    _ = ∫⁻ q, ENNReal.ofReal (energyDensity N f hf.differentiable (deckMap N g⁻¹ q))
        ∂principalBundleMeasure N := by
      apply lintegral_congr
      intro q
      exact congrArg ENNReal.ofReal (deckScalar_energyDensity N g f hf.differentiable q)
    _ = _ := (deckMap_measurePreserving N g⁻¹).lintegral_comp
      (ENNReal.measurable_ofReal.comp (energyDensity_continuous N f hf).measurable)

end InitialGap.PrincipalDeckEnergy20261016
