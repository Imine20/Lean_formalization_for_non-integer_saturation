import InitialGap.EuclideanComplexClosability

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalGradientClosability20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalWeightedCutoff20261016
open PrincipalWeightedL2Transport20261016 PrincipalActualCutoffTransport20261016
open PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalInvariantEnergy20261016 PrincipalCutoffGradient20261016
open PrincipalScalarLocalControl20261016 PrincipalMeasurableGradient20261016
open PrincipalFrameRotation20261016 PrincipalHyperbolicDifferential20261016
open PrincipalCutoffLimits20261016 PrincipalLocalWeakTesting20261016
open EuclideanComplex20261016

variable (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (u : ℕ → scalarL2Core N) (g : Lp ℂ 2 (principalBundleMeasure N))
    (hu : Tendsto (fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0))
    (hg : Tendsto (fun j => l2GradientOperator N (u j)) atTop (𝓝 g))
    (q : PrincipalSurface N) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ (complexChart N hN.out q).target)

include hu hg hχ

/-- Euclidean weak closedness forces every actual directional cutoff limit to vanish. -/
theorem cutoff_direction_zero (v : ℂ) :
    directionL2 v (vectorCutoff N hN.out q c χ g) = 0 := by
  apply classical_coordinate_closable v
    (fun j w => χ w * scalarLift N ((scalarCoreEquiv N).symm (u j)) w)
    (fun j => cutoffLift_contDiff N _ ((scalarCoreEquiv N).symm (u j)).property.1 c χ
      (cutoff_upper N hN.out q c χ hχ))
    (fun j => cutoffLift_hasCompactSupport N _ c χ)
  · exact core_cutoff_scalar_tendsto_zero N hN.out q c χ hχ u hu
  · exact core_cutoff_derivative_tendsto N hN.out q c χ hχ u g hu hg v

/-- Directions 1 and I separate the actual vector cutoff. -/
theorem vectorCutoff_zero : vectorCutoff N hN.out q c χ g = 0 := by
  have h1 := cutoff_direction_zero N u g hu hg q c χ hχ 1
  have hI := cutoff_direction_zero N u g hu hg q c χ hχ Complex.I
  have ha := directionL2_ae 1 (vectorCutoff N hN.out q c χ g)
  have hb := directionL2_ae Complex.I (vectorCutoff N hN.out q c χ g)
  rw [h1] at ha
  rw [hI] at hb
  apply Lp.ext
  filter_upwards [ha, hb, Lp.coeFn_zero ℝ 2 (volume : Measure ℂ),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with w hw1 hwI hz hzC
  rw [hzC]
  apply Complex.ext
  · simpa [Complex.inner, hz] using hw1.symm
  · simpa [Complex.inner, hz] using hwI.symm

/-- The input limit vanishes on the actual positive inner ball of every test bump. -/
theorem innerBall_pullback_zero :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball c χ.rIn),
      g ((complexChart N hN.out q).symm w) = 0 := by
  have he := weightedL2_ae N hN.out q (vectorCoefficient N hN.out c χ)
    (vectorCoefficient_measurable N hN.out c χ) 1 zero_le_one
    (vector_coefficient_bound N hN.out q c χ) g
  change (vectorCutoff N hN.out q c χ g : ℂ → ℂ) =ᵐ[volume] _ at he
  rw [vectorCutoff_zero N u g hu hg q c χ hχ] at he
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with w hw hz hwb
  have hclosed : w ∈ closedBall c χ.rOut :=
    closedBall_subset_closedBall χ.rIn_lt_rOut.le (ball_subset_closedBall hwb)
  have hwt := hχ hclosed
  have hchi : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hwb)
  have hy := complexChart_target_im_pos N hN.out q w hwt
  have hr : frameRotation N hN.out (UpperHalfPlane.ofComplex w) ≠ 0 := by
    intro hh
    have hn := PrincipalLocalEnergyTransport20261016.frameRotation_norm N hN.out (UpperHalfPlane.ofComplex w)
    simpa [hh] using hn
  rw [hz, weightedFn, Set.indicator_of_mem hwt] at hw
  have hn : vectorCoefficient N hN.out c χ w ≠ 0 := by
    unfold vectorCoefficient
    rw [hchi]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hy.ne')) (inv_ne_zero hr)
  exact (mul_eq_zero.mp hw.symm).resolve_left hn

omit hu hg hχ

/-- Every point of an actual open target admits a genuine test bump. -/
lemma exists_testBump {s : Set ℂ} (hs : IsOpen s) (x : s) :
    ∃ χ : ContDiffBump x.val, closedBall x.val χ.rOut ⊆ s := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds x.property)
  let χ : ContDiffBump x.val := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨χ, ?_⟩
  intro w hw
  apply hb
  have hd : dist w x.val ≤ ε / 2 := hw
  change dist w x.val < ε
  linarith

include hu hg in
/-- Countably many actual positive inner balls globalize cutoff vanishing on one target. -/
theorem chart_pullback_zero :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (complexChart N hN.out q).target,
      g ((complexChart N hN.out q).symm w) = 0 := by
  let s := (complexChart N hN.out q).target
  have hb : ∀ x : s, ∃ χ : ContDiffBump x.val, closedBall x.val χ.rOut ⊆ s :=
    exists_testBump (complexChart N hN.out q).open_target
  choose χ hχ using hb
  have hl : IsLindelof s := IsLindelof.of_coe
  obtain ⟨r, hr, hcover⟩ := hl.elim_countable_subcover
    (fun x : s => ball x.val (χ x).rIn) (fun _ => isOpen_ball) (by
      intro w hw
      exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (χ ⟨w, hw⟩).rIn_pos⟩)
  have hall : ∀ᵐ w ∂(volume : Measure ℂ).restrict (⋃ x ∈ r, ball x.val (χ x).rIn),
      g ((complexChart N hN.out q).symm w) = 0 := by
    apply (ae_restrict_biUnion_iff _ hr _).mpr
    intro x _
    exact innerBall_pullback_zero N u g hu hg q x.val (χ x) (hχ x)
  exact ae_restrict_of_ae_restrict_of_subset hcover hall

include hu hg in
/-- The same canonical inverse-chart measure transfers local zero back to the quotient. -/
theorem quotient_chart_zero :
    ∀ᵐ x ∂(principalBundleMeasure N).restrict (principalChart N hN.out q).source, g x = 0 := by
  have h := chart_pullback_zero N u g hu hg q
  have hs := (complexChart N hN.out q).open_target.measurableSet
  have hvol := (ae_restrict_iff' hs).mp h
  have hd := (withDensity_absolutelyContinuous (volume : Measure ℂ) areaWeight).ae_le hvol
  have hden := (ae_restrict_iff' hs).mpr hd
  rw [← complexChart_inverse_map N hN.out q]
  apply (ae_map_iff (complexChart_inverse_measurable N hN.out q).aemeasurable ?_).mpr hden
  exact (Lp.stronglyMeasurable g).measurable (measurableSet_singleton 0)

/-- Sequential graph closability of the original densely defined linear quotient gradient. -/
theorem l2GradientOperator_closable :
    Tendsto (fun j => (u j : Lp ℝ 2 (principalBundleMeasure N))) atTop (𝓝 0) →
    Tendsto (fun j => l2GradientOperator N (u j)) atTop (𝓝 g) → g = 0 := by
  intro hu hg
  apply eq_zero_of_chart_ae N hN.out g
  intro n
  exact quotient_chart_zero N u g hu hg (chartCenters N hN.out n)

end InitialGap.PrincipalGradientClosability20261016
