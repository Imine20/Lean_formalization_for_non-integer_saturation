import InitialGap.PrincipalLocalSecondGreen

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory Metric
open scoped ContDiff
namespace InitialGap.PrincipalLiftedClassicalLaplacian20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalLocalHomeomorphism20261016 PrincipalComplexAtlas20261016
open PrincipalLocalSecondGreen20261016

/-- Actual second-order hyperbolic expression on the original scalar lift.
This is an ambient expression; quotient descent is a separate obligation. -/
def liftedClassicalLaplacian (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℍ) : ℝ :=
  z.im ^ 2 * positiveCoordinateTrace (scalarLift N f) (z : ℂ)

/-- Exact cancellation against the genuine hyperbolic coordinate area factor. -/
lemma liftedClassicalLaplacian_area_cancellation (N : ℕ) (f : PrincipalSurface N → ℝ)
    (z : ℍ) :
    (1 / z.im ^ 2) * liftedClassicalLaplacian N f z =
      positiveCoordinateTrace (scalarLift N f) (z : ℂ) := by
  unfold liftedClassicalLaplacian
  have hy := z.im_pos.ne'
  field_simp

lemma coordinateDeriv_smoothAt (v : ℂ) (f : ℂ → ℝ) (z : ℂ)
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (coordinateDeriv v f) z := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- Continuity of the actual lifted classical expression follows from actual smoothness. -/
theorem liftedClassicalLaplacian_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous (liftedClassicalLaplacian N f) := by
  have hd (v : ℂ) : Continuous (fun z : ℍ =>
      coordinateDeriv v (coordinateDeriv v (scalarLift N f)) (z : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (coordinateDeriv_smoothAt v _ _ (coordinateDeriv_smoothAt v _ _ (hf z))).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  exact (UpperHalfPlane.continuous_im.pow 2).mul ((hd 1).add (hd Complex.I)).neg

/-- No ambient derivative can create support outside the actual quotient scalar support. -/
theorem liftedClassicalLaplacian_zero_off_support (N : ℕ) (f : PrincipalSurface N → ℝ)
    (z : ℍ) (hz : principalProjection N z ∉ tsupport f) :
    liftedClassicalLaplacian N f z = 0 := by
  have he : f =ᶠ[𝓝 (principalProjection N z)] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : (z : ℂ) ∈ complexCoordinate.target := by
    rw [complexCoordinate_target]
    exact ⟨z,rfl⟩
  have hcont : ContinuousAt (fun w : ℂ => principalProjection N (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
    (principalProjection_openQuotient N).continuous.continuousAt.comp
      (complexCoordinate.symm.continuousAt ht)
  have hcont' : Tendsto (fun w : ℂ => principalProjection N (UpperHalfPlane.ofComplex w))
      (𝓝 (z : ℂ)) (𝓝 (principalProjection N z)) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hcont.tendsto
  have hl : scalarLift N f =ᶠ[𝓝 (z : ℂ)] (fun _ => 0) := he.comp_tendsto hcont'
  have hs : (z : ℂ) ∉ tsupport (scalarLift N f) :=
    notMem_tsupport_iff_eventuallyEq.mpr hl
  have htrace : positiveCoordinateTrace (scalarLift N f) (z : ℂ) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hs (positiveCoordinateTrace_tsupport _ h))
  simp [liftedClassicalLaplacian, htrace]

/-- Actual compact smooth support meets only finitely many chosen quotient charts.
No compactness assertion about the entire noncompact quotient is used. -/
theorem compactSmooth_finite_chart_cover (N : ℕ) [hN : Fact (3 ≤ N)]
    (f : PrincipalGradientOperator20261016.compactSmoothSpace N) :
    ∃ s : Finset (PrincipalSurface N),
      tsupport (f : PrincipalSurface N → ℝ) ⊆
        ⋃ q ∈ s, (complexChart N hN.out q).source := by
  apply f.property.2.isCompact.elim_finite_subcover
    (fun q : PrincipalSurface N => (complexChart N hN.out q).source)
    (fun q => (complexChart N hN.out q).open_source)
  intro q hq
  exact Set.mem_iUnion.mpr ⟨q,mem_complexChart_source N hN.out q⟩

end InitialGap.PrincipalLiftedClassicalLaplacian20261016
