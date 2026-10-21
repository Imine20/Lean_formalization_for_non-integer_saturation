import GraphInterpolation.ConcretePointwiseEnergyV1

/-!
# Actual global modular-domain gradient bound

SOURCE_ONLY_NOT_COMPILED. The actual gradient is locally zero off the actual
closed cutoff support. On the support the proved height bound is3Y. This
extends the compact-core finite-energy estimate to the ENTIRE original modular
domain with a finite constant afterY and beforeALLlevels/data. The remaining
radial term retains its actual y^2 factor for later exact area-weight cancellation.
No geometric integration or uniform graph gap is asserted here.
-/
namespace GraphInterpolation.ConcreteGlobalPointwiseEnergyV1
open Set UpperHalfPlane Filter Topology InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalInvariantEnergy20261016 InitialGap.PrincipalHyperbolicDifferential20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioFDProfileV1 GraphInterpolation.ConcreteHGMembershipV1
open GraphInterpolation.ConcreteCoefficientDerivativeV1 GraphInterpolation.ConcreteFiniteAlphabetV1
open GraphInterpolation.ConcreteGradientExpansionV1 GraphInterpolation.ConcretePointwiseEnergyV1
open ConductorTower20261016
open scoped MatrixGroups BigOperators
noncomputable section

/-- Off the CLOSED support the actual scalar lift is locally zero in its REAL coordinate. -/
theorem actualGradientY_zero_off_tsupport (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ)
    (z : ℍ) (hz : z ∉ tsupport (ratioY Y)) : actualGradientY n Y f z = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using
      (ConcreteCoefficientDerivativeV1.ofComplex_real_contMDiffAt z).continuousAt.tendsto
  have hec := he.comp_tendsto ht
  have hzero : scalarLift (3 ^ (n + 1)) (actualCandidate n Y f) =ᶠ[𝓝 (z : ℂ)]
      (fun _ : ℂ => (0 : ℝ)) := by
    filter_upwards [hec] with w hw
    change ratioY Y (UpperHalfPlane.ofComplex w) *
      graphLift n (rhoY (2 * Y)) f (UpperHalfPlane.ofComplex w) = 0
    change ratioY Y (UpperHalfPlane.ofComplex w) = 0 at hw
    rw [hw, zero_mul]
  rw [actualGradientY, hzero.fderiv_eq]
  simp [gradientCoordinates]

/-- One derived constant controls the full FD at every original congruence level. -/
theorem exists_actual_fd_pointwise_energy_constant (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ),
      z ∈ ModularGroup.fd →
      z.im ^ 2 * (∑ x : OriginalGroup n,
        Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ≤
        2 * z.im ^ 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
          C * rawEnergy (reducedList (n + 1)) f := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_actual_pointwise_energy_constant Y hY
  refine ⟨C * (3 * Y) ^ 2, mul_nonneg hC0 (sq_nonneg _), ?_⟩
  intro n f z hfd
  by_cases hz : z ∈ actualCoreSet Y
  · have hh : z.im ≤ 3 * Y := ratioY_tsupport_height_le Y hY z hz.2
    have hs : z.im ^ 2 ≤ (3 * Y) ^ 2 :=
      (sq_le_sq₀ z.im_pos.le (by linarith : 0 ≤ 3 * Y)).mpr hh
    have hbound := mul_le_mul_of_nonneg_right hs
      (mul_nonneg hC0 (rawEnergy_nonneg (reducedList (n + 1)) f))
    calc
      _ ≤ z.im ^ 2 * (2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
          C * rawEnergy (reducedList (n + 1)) f) :=
        mul_le_mul_of_nonneg_left (hC n f z hz) (sq_nonneg z.im)
      _ = 2 * z.im ^ 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
          z.im ^ 2 * (C * rawEnergy (reducedList (n + 1)) f) := by ring
      _ ≤ 2 * z.im ^ 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
          (3 * Y) ^ 2 * (C * rawEnergy (reducedList (n + 1)) f) := add_le_add (le_refl _) hbound
      _ = _ := by ring
  · have hnot : z ∉ tsupport (ratioY Y) := fun h => hz ⟨hfd, h⟩
    have hg (x : OriginalGroup n) : actualGradientY n Y (fun u => f (u * x)) z = 0 :=
      actualGradientY_zero_off_tsupport n Y _ z hnot
    have hr : 0 ≤ 2 * z.im ^ 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) := by
      have hsum : (0 : ℝ) ≤ ∑ x : OriginalGroup n, (f x) ^ 2 :=
        Finset.sum_nonneg (fun x _ => sq_nonneg (f x))
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z.im))
          (Complex.normSq_nonneg _)) hsum
    have he : 0 ≤ (C * (3 * Y) ^ 2) * rawEnergy (reducedList (n + 1)) f :=
      mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (rawEnergy_nonneg _ _)
    simpa only [hg, Complex.normSq_zero, Finset.sum_const_zero, mul_zero] using add_nonneg hr he

end
end GraphInterpolation.ConcreteGlobalPointwiseEnergyV1
