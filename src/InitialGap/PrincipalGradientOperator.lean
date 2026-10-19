import InitialGap.PrincipalMeasurableGradient

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalGradientOperator20261016
open AnalyticDensity20261016 PrincipalCompactEnergy20261016 PrincipalInvariantEnergy20261016
open PrincipalMeasurableGradient20261016 PrincipalLocalHomeomorphism20261016

/-- The actual compact smooth scalar function domain, not an output certificate. -/
def compactSmoothSpace (N : ℕ) : Submodule ℝ (PrincipalSurface N → ℝ) where
  carrier := {f | SmoothScalar N f ∧ HasCompactSupport f}
  zero_mem' := ⟨fun _ => contDiffAt_const,
    HasCompactSupport.intro' isCompact_empty isClosed_empty (fun _ _ => rfl)⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun z => (hf.1 z).add (hg.1 z), hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun z => (hf.1 z).const_smul c, ?_⟩
    exact hf.2.comp_left (g := fun r : ℝ => c * r) (by simp)

/-- A genuine linear L² gradient in the derived measurable orthonormal frame.
Its graph closability is a separate analytic obligation. -/
def gradientOperator (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    compactSmoothSpace N →ₗ[ℝ] Lp ℂ 2 (principalBundleMeasure N) where
  toFun f := gradientL2 N hN f f.property.1 f.property.2
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [gradientL2_ae N hN (f+g) (f+g).property.1 (f+g).property.2,
      gradientL2_ae N hN f f.property.1 f.property.2,
      gradientL2_ae N hN g g.property.1 g.property.2,
      Lp.coeFn_add (gradientL2 N hN f f.property.1 f.property.2)
        (gradientL2 N hN g g.property.1 g.property.2)] with q hfg hf hg hadd
    simp only [Submodule.coe_add] at *
    rw [hfg,hadd]
    simp only [Pi.add_apply, hf, hg]
    exact congrFun (frameGradient_add N hN f g f.property.1.differentiable
      g.property.1.differentiable) q
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [gradientL2_ae N hN (c • f) (c • f).property.1 (c • f).property.2,
      gradientL2_ae N hN f f.property.1 f.property.2,
      Lp.coeFn_smul c (gradientL2 N hN f f.property.1 f.property.2)] with q hcf hf hsmul
    simp only [Submodule.coe_smul, RingHom.id_apply] at *
    rw [hcf,hsmul]
    simp only [Pi.smul_apply, hf]
    exact congrFun (frameGradient_smul N hN f f.property.1.differentiable c) q

theorem smoothScalar_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous f := by
  apply (principalProjection_openQuotient N).isQuotientMap.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro z
  have h := (hf z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  simpa only [scalarLift, Function.comp_def, UpperHalfPlane.ofComplex_apply] using h

/-- Scalar embedding of the same actual compact smooth function domain. -/
def scalarOperator (N : ℕ) [NeZero N] :
    compactSmoothSpace N →ₗ[ℝ] Lp ℝ 2 (principalBundleMeasure N) := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  let mem : ∀ f : compactSmoothSpace N, MemLp (f : PrincipalSurface N → ℝ) 2
      (principalBundleMeasure N) := fun f =>
    (smoothScalar_continuous N f f.property.1).memLp_of_hasCompactSupport f.property.2
  exact {
    toFun := fun f => (mem f).toLp f
    map_add' := fun f g => by exact (mem f).toLp_add (mem g)
    map_smul' := fun c f => by rfl }

end InitialGap.PrincipalGradientOperator20261016

namespace InitialGap.PrincipalGradientOperator20261016
open AnalyticDensity20261016 PrincipalCompactEnergy20261016 PrincipalInvariantEnergy20261016
open PrincipalMeasurableGradient20261016 PrincipalSmoothEnergyBridge20261016
open scoped Manifold

/-- Every actual compactly supported smooth quotient function lies in the
constructed operator domain, using the proved same-atlas bridge. -/
def compactSmoothOfContMDiff (N : ℕ) [Fact (3 ≤ N)] (f : PrincipalSurface N → ℝ)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) : compactSmoothSpace N :=
  ⟨f, contMDiff_smoothScalar N f hf, hc⟩

/-- The L² vector norm is exactly the integrated genuine geometric energy. -/
theorem gradientOperator_norm_sq (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : compactSmoothSpace N) :
    ‖gradientOperator N hN f‖ ^ 2 =
      ∫ q, energyDensity N f f.property.1.differentiable q ∂principalBundleMeasure N := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientL2_ae N hN f f.property.1 f.property.2] with q hq
  change inner ℝ (gradientL2 N hN f f.property.1 f.property.2 q)
    (gradientL2 N hN f f.property.1 f.property.2 q) = _
  rw [hq, real_inner_self_eq_norm_sq, Complex.sq_norm]
  exact frameGradient_normSq N hN f f.property.1.differentiable q

/-- Exact identification of the canonical Dirichlet energy with the norm of
the constructed LINEAR gradient, with no form/closability premise. -/
theorem dirichletEnergy_eq_gradientOperator (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : compactSmoothSpace N) :
    dirichletEnergy N f f.property.1.differentiable =
      ENNReal.ofReal (‖gradientOperator N hN f‖ ^ 2) := by
  rw [gradientOperator_norm_sq]
  unfold dirichletEnergy
  exact (ofReal_integral_eq_lintegral_ofReal
    (compact_energy_integrable N f f.property.1 f.property.2)
    (ae_of_all _ (energyDensity_nonneg N f f.property.1.differentiable))).symm

end InitialGap.PrincipalGradientOperator20261016
