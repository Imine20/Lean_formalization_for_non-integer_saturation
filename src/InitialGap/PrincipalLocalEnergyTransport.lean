import InitialGap.PrincipalL2GradientDomain

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalLocalEnergyTransport20261016
open AnalyticDensity20261016 PrincipalFrameRotation20261016 PrincipalMeasurableGradient20261016
open PrincipalCompactEnergy20261016 PrincipalInvariantEnergy20261016
open PrincipalLocalHomeomorphism20261016 PrincipalChartMeasure20261016
open PrincipalChartTransport20261016

lemma frameRotation_norm (N : ℕ) (hN : 3 ≤ N) (z : ℍ) : ‖frameRotation N hN z‖ = 1 := by
  have h := frameRotation_normSq N hN z
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (frameRotation N hN z)]

/-- Exact pointwise comparison for DIFFERENCES of genuine local gradients,
using a single derived rotation independent of either scalar function. -/
theorem normalized_gradient_difference_norm (N : ℕ) (hN : 3 ≤ N)
    (f g : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f)
    (hg : DifferentiableScalar N g) (z : ℍ) :
    ‖orthonormalGradient N f z - orthonormalGradient N g z‖ =
      ‖frameGradient N hN f (principalProjection N z) -
        frameGradient N hN g (principalProjection N z)‖ := by
  rw [frameGradient_rotation N hN f hf z, frameGradient_rotation N hN g hg z,
    ← mul_sub, norm_mul, frameRotation_norm, one_mul]

/-- Actual canonical chart measure transport for local normalized-gradient
differences, not an assumed local/global norm equivalence. -/
theorem normalized_gradient_chart_lintegral (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (hg : SmoothScalar N g)
    (q : PrincipalSurface N) :
    (∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖orthonormalGradient N f z - orthonormalGradient N g z‖ ^ 2)
        ∂halfPlaneArea) =
    ∫⁻ x in (principalChart N hN q).source,
      ENNReal.ofReal (‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2)
        ∂principalBundleMeasure N := by
  have hm : Measurable (fun x =>
      ENNReal.ofReal (‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2)) :=
    (((frameGradient_measurable N hN f hf).sub
      (frameGradient_measurable N hN g hg)).norm.pow_const 2).ennreal_ofReal
  rw [← principalChart_inverse_map N hN q, lintegral_map hm
    (principalChart_inverse_measurable N hN q)]
  apply lintegral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [principalChart_inverse]
  exact congrArg ENNReal.ofReal (congrArg (fun x : ℝ => x ^ 2)
    (normalized_gradient_difference_norm N hN f g hf.differentiable hg.differentiable z))

/-- Local canonical gradient differences are controlled by the full canonical
frame-gradient difference, a concrete prerequisite for quotient closability. -/
theorem normalized_gradient_chart_le_global (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (hg : SmoothScalar N g)
    (q : PrincipalSurface N) :
    (∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖orthonormalGradient N f z - orthonormalGradient N g z‖ ^ 2)
        ∂halfPlaneArea) ≤
    ∫⁻ x, ENNReal.ofReal (‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2)
        ∂principalBundleMeasure N := by
  rw [normalized_gradient_chart_lintegral N hN f g hf hg q]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end InitialGap.PrincipalLocalEnergyTransport20261016

namespace InitialGap.PrincipalLocalEnergyTransport20261016
open AnalyticDensity20261016 PrincipalGradientOperator20261016
open PrincipalMeasurableGradient20261016 PrincipalLocalHomeomorphism20261016

/-- The global difference energy is exactly the difference norm of the actual
linear canonical L² gradient, with all representatives handled almost everywhere. -/
theorem gradient_difference_lintegral (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : compactSmoothSpace N) :
    (∫⁻ x, ENNReal.ofReal (‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2)
      ∂principalBundleMeasure N) =
      ENNReal.ofReal (‖gradientOperator N hN f - gradientOperator N hN g‖ ^ 2) := by
  have hm := (frameGradient_memLp N hN f f.property.1 f.property.2).sub
    (frameGradient_memLp N hN g g.property.1 g.property.2)
  have hi : Integrable (fun x => ‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2)
      (principalBundleMeasure N) := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he : ‖gradientOperator N hN f - gradientOperator N hN g‖ ^ 2 =
      ∫ x, ‖frameGradient N hN f x - frameGradient N hN g x‖ ^ 2
        ∂principalBundleMeasure N := by
    change ‖gradientL2 N hN f f.property.1 f.property.2 -
      gradientL2 N hN g g.property.1 g.property.2‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (gradientL2 N hN f f.property.1 f.property.2)
        (gradientL2 N hN g g.property.1 g.property.2),
      gradientL2_ae N hN f f.property.1 f.property.2,
      gradientL2_ae N hN g g.property.1 g.property.2] with x hsub hf hg
    rw [hsub]
    simp only [Pi.sub_apply,hf,hg,real_inner_self_eq_norm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _)), he]

/-- Concrete canonical L² control of every actual local normalized-gradient
difference. This transfers Cauchy estimates without a supplied chart norm premise. -/
theorem normalized_gradient_chart_le_operator (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : compactSmoothSpace N) (q : PrincipalSurface N) :
    (∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖orthonormalGradient N f z - orthonormalGradient N g z‖ ^ 2)
        ∂halfPlaneArea) ≤
      ENNReal.ofReal (‖gradientOperator N hN f - gradientOperator N hN g‖ ^ 2) := by
  rw [← gradient_difference_lintegral N hN f g]
  exact normalized_gradient_chart_le_global N hN f g f.property.1 g.property.1 q

end InitialGap.PrincipalLocalEnergyTransport20261016
