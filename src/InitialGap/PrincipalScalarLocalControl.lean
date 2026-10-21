import InitialGap.PrincipalLocalEnergyTransport

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter
open scoped ENNReal
namespace InitialGap.PrincipalScalarLocalControl20261016
open AnalyticDensity20261016 PrincipalGradientOperator20261016
open PrincipalL2GradientDomain20261016 PrincipalLocalHomeomorphism20261016
open PrincipalChartMeasure20261016 PrincipalChartTransport20261016

/-- Canonical scalar chart transport for differences of actual smooth core functions. -/
theorem scalar_difference_chart_lintegral (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : compactSmoothSpace N) (q : PrincipalSurface N) :
    (∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖f.val (principalProjection N z) - g.val (principalProjection N z)‖ ^ 2)
        ∂halfPlaneArea) =
    ∫⁻ x in (principalChart N hN q).source,
      ENNReal.ofReal (‖f.val x - g.val x‖ ^ 2) ∂principalBundleMeasure N := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  have hm : Measurable (fun x => ENNReal.ofReal (‖f.val x - g.val x‖ ^ 2)) :=
    (((smoothScalar_continuous N f f.property.1).measurable.sub
      (smoothScalar_continuous N g g.property.1).measurable).norm.pow_const 2).ennreal_ofReal
  rw [← principalChart_inverse_map N hN q,
    lintegral_map hm (principalChart_inverse_measurable N hN q)]
  apply lintegral_congr
  intro z
  rw [principalChart_inverse]

/-- Exact scalar difference energy on the unchanged global scalar L² space. -/
theorem scalar_difference_lintegral (N : ℕ) [NeZero N] (f g : compactSmoothSpace N) :
    (∫⁻ x, ENNReal.ofReal (‖f.val x - g.val x‖ ^ 2) ∂principalBundleMeasure N) =
      ENNReal.ofReal (‖scalarOperator N f - scalarOperator N g‖ ^ 2) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  have hf : MemLp (f : PrincipalSurface N → ℝ) 2 (principalBundleMeasure N) :=
    (smoothScalar_continuous N f f.property.1).memLp_of_hasCompactSupport f.property.2
  have hg : MemLp (g : PrincipalSurface N → ℝ) 2 (principalBundleMeasure N) :=
    (smoothScalar_continuous N g g.property.1).memLp_of_hasCompactSupport g.property.2
  have hi : Integrable (fun x => ‖f.val x - g.val x‖ ^ 2) (principalBundleMeasure N) :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have he : ‖scalarOperator N f - scalarOperator N g‖ ^ 2 =
      ∫ x, ‖f.val x - g.val x‖ ^ 2 ∂principalBundleMeasure N := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (scalarOperator N f) (scalarOperator N g),
      scalarOperator_ae N f, scalarOperator_ae N g] with x hs hf hg
    rw [hs]
    simp only [Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _)), he]

/-- Scalar restriction control derived from exact canonical chart area. -/
theorem scalar_difference_chart_le_operator (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f g : compactSmoothSpace N) (q : PrincipalSurface N) :
    (∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖f.val (principalProjection N z) - g.val (principalProjection N z)‖ ^ 2)
        ∂halfPlaneArea) ≤
      ENNReal.ofReal (‖scalarOperator N f - scalarOperator N g‖ ^ 2) := by
  rw [scalar_difference_chart_lintegral N hN f g q, ← scalar_difference_lintegral N f g]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- Null convergence of the actual scalar L² core forces null local scalar
energy in every canonical chart. No local convergence hypothesis is added. -/
theorem scalar_chart_lintegral_tendsto_zero (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : ℕ → compactSmoothSpace N) (q : PrincipalSurface N)
    (hf : Tendsto (fun j => scalarOperator N (f j)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ z in (principalChart N hN q).target,
      ENNReal.ofReal (‖(f j).val (principalProjection N z)‖ ^ 2) ∂halfPlaneArea)
      atTop (𝓝 0) := by
  have hbound (j : ℕ) := scalar_difference_chart_le_operator N hN (f j) 0 q
  simp only [Submodule.coe_zero, Pi.zero_apply, sub_zero, map_zero] at hbound
  have hlim : Tendsto (fun j => ENNReal.ofReal (‖scalarOperator N (f j)‖ ^ 2))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun j => ‖scalarOperator N (f j)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hf.norm.pow 2
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hbound

/-- Every element of the actual L² core has its derived smooth compact
representative, with exact equality of scalar L² classes. -/
theorem scalarOperator_coreRepresentative (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (u : scalarL2Core N) :
    scalarOperator N ((scalarCoreEquiv N).symm u) = (u : Lp ℝ 2 (principalBundleMeasure N)) := by
  exact congrArg Subtype.val ((scalarCoreEquiv N).apply_symm_apply u)

/-- The chart scalar null estimate applies to an arbitrary sequence from the
original L² core, with no additional smooth representative assumption. -/
theorem core_scalar_chart_lintegral_tendsto_zero (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (u : ℕ → scalarL2Core N) (q : PrincipalSurface N)
    (hu : Tendsto (fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ z in (principalChart N hN.out q).target,
      ENNReal.ofReal (‖((scalarCoreEquiv N).symm (u j)).val (principalProjection N z)‖ ^ 2)
        ∂halfPlaneArea) atTop (𝓝 0) := by
  apply scalar_chart_lintegral_tendsto_zero N hN.out
  simpa only [scalarOperator_coreRepresentative] using hu

/-- The countable actual chart cover globalizes local almost-everywhere zero.
This is only the globalization step; local vanishing still has to be proved. -/
theorem eq_zero_of_chart_ae (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (g : Lp ℂ 2 (principalBundleMeasure N))
    (hg : ∀ n, ∀ᵐ x ∂(principalBundleMeasure N).restrict
      (principalChart N hN (PrincipalMeasurableGradient20261016.chartCenters N hN n)).source,
      g x = 0) : g = 0 := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  have hlocal : ∀ n, ∀ᵐ x ∂principalBundleMeasure N,
      x ∈ (principalChart N hN (PrincipalMeasurableGradient20261016.chartCenters N hN n)).source →
        g x = 0 := by
    intro n
    exact (ae_restrict_iff' (principalChart N hN _).open_source.measurableSet).mp (hg n)
  have hz : ∀ᵐ x ∂principalBundleMeasure N, g x = 0 := by
    filter_upwards [ae_all_iff.mpr hlocal] with x hx
    obtain ⟨n, hn⟩ := PrincipalMeasurableGradient20261016.chartCenters_cover N hN x
    exact hx n hn
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 (principalBundleMeasure N)] with x hx hzero
  exact hx.trans hzero.symm

end InitialGap.PrincipalScalarLocalControl20261016
