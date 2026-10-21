import GraphInterpolation.ConcreteBundleIntegralV1
import GraphInterpolation.ConcreteGlobalPointwiseEnergyV1
import GraphInterpolation.ConcreteFDCutoffCostV1

/-!
# Original five-letter energy transferred to the actual Hilbert candidate

SOURCE_NOT_COMPILED. Every geometric ingredient is the actual two-scale seed,
invariant ratio, original scalar lift and original full-coset bundle measure.
The central measure factor 1/2 cancels the radial pointwise factor 2. The true
modular area is at most 2, so the same graph constant suffices. One fixed D is
chosen before every Y; C may depend on Y and precedes every level and datum.
No geometric energy, measurability or spectral certificate is an input. This
energy comparison by itself does not establish a uniform ambient gap.
-/

namespace GraphInterpolation.ConcreteTransferEnergyV1
open Set UpperHalfPlane MeasureTheory
open InitialGap.AnalyticDensity20261016 InitialGap.CanonicalUnfolding20261016
open InitialGap.PrincipalInvariantEnergy20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalHyperbolicDifferential20261016
open GraphInterpolation.ConcreteHGMembershipV1
open GraphInterpolation.ConcreteGradientExpansionV1
open GraphInterpolation.ConcreteBundleIntegralV1
open GraphInterpolation.ConcreteGlobalPointwiseEnergyV1
open GraphInterpolation.ConcreteRadialCutoffCostV1
open GraphInterpolation.ConcreteFDCutoffCostV1
open ConductorTower20261016
open scoped MatrixGroups ENNReal BigOperators
noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩

/-- The actual original Hilbert gradient norm is the original geometric energy. -/
theorem actualHilbert_gradient_norm_sq_eq_dirichlet
    (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (f : OriginalGroup n → ℝ) :
    ENNReal.ofReal (‖gradientProjection _ (actualHilbert n Y hY f)‖ ^ 2) =
      dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
        (actualCandidate_smoothScalar n Y hY f).differentiable := by
  have h := actualHilbert_energy n Y hY f
  change ENNReal.ofReal (inner ℝ (gradientProjection _ (actualHilbert n Y hY f))
    (gradientProjection _ (actualHilbert n Y hY f))) =
      dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
        (actualCandidate_smoothScalar n Y hY f).differentiable at h
  rw [real_inner_self_eq_norm_sq] at h
  exact h

/-- Actual integration, with fixed radial error before every cutoff scale. -/
theorem exists_actual_dirichlet_transfer_constants :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y : ℝ) (hY : 4 ≤ Y), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (f : OriginalGroup n → ℝ),
        dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
          (actualCandidate_smoothScalar n Y hY f).differentiable ≤
          ENNReal.ofReal (C * rawEnergy (reducedList (n + 1)) f +
            (D / Y) * ∑ x : OriginalGroup n, (f x) ^ 2) := by
  classical
  obtain ⟨D, hD, hFD⟩ := exists_fd_cutoff_dirichlet_constant
  refine ⟨D, hD, ?_⟩
  intro Y hY
  obtain ⟨C, hC0, hC⟩ := exists_actual_fd_pointwise_energy_constant Y hY
  refine ⟨C, hC0, ?_⟩
  intro n f
  let E : ℝ := rawEnergy (reducedList (n + 1)) f
  let Q : ℝ := ∑ x : OriginalGroup n, (f x) ^ 2
  let R : ℍ → ℝ := fun z => z.im ^ 2 * (deriv (psiY Y) z.im) ^ 2
  have hE : 0 ≤ E := rawEnergy_nonneg _ _
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun x _ => sq_nonneg (f x))
  have h2Q : 0 ≤ 2 * Q := mul_nonneg (by norm_num) hQ
  have hCE : 0 ≤ C * E := mul_nonneg hC0 hE
  have hDY : 0 ≤ D / Y := div_nonneg hD (by linarith)
  have hR0 (z : ℍ) : 0 ≤ R z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : Continuous (deriv (psiY Y)) := (psiY_contDiff Y).continuous_deriv (by simp)
  have hRm : Measurable (fun z : ℍ => ENNReal.ofReal (R z)) := by
    dsimp [R]
    fun_prop
  have hR (z : ℍ) (hz : z ∈ ModularGroup.fd) :
      R z = z.im ^ 2 * Complex.normSq (ratioGradientY Y z) := by
    change z.im ^ 2 * (deriv (psiY Y) z.im) ^ 2 = fdCutoffEnergyY Y z
    exact (fdCutoffEnergyY_on_fd Y hY z hz).symm
  have hRI : (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (R z) ∂halfPlaneArea) ≤
      ENNReal.ofReal (D / Y) := by
    calc
      _ = ∫⁻ z in ModularGroup.fd, ENNReal.ofReal (fdCutoffEnergyY Y z) ∂halfPlaneArea :=
        setLIntegral_congr_fun modularFD_measurable (fun z hz =>
          congrArg ENNReal.ofReal (fdCutoffEnergyY_on_fd Y hY z hz).symm)
      _ ≤ _ := hFD Y hY
  have hbound :
      (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (z.im ^ 2 *
        ∑ x : OriginalGroup n,
          Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea) ≤
        ENNReal.ofReal (2 * Q) *
          (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (R z) ∂halfPlaneArea) +
            ENNReal.ofReal (C * E) * halfPlaneArea ModularGroup.fd := by
    calc
      _ ≤ ∫⁻ z in ModularGroup.fd,
          ENNReal.ofReal ((2 * Q) * R z + C * E) ∂halfPlaneArea := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem modularFD_measurable] with z hz
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 2 * z.im ^ 2 * Complex.normSq (ratioGradientY Y z) *
              (∑ x : OriginalGroup n, (f x) ^ 2) +
                C * rawEnergy (reducedList (n + 1)) f := hC n f z hz
          _ = _ := by rw [hR z hz]; dsimp [Q, E]; ring
      _ = ∫⁻ z in ModularGroup.fd,
          (ENNReal.ofReal (2 * Q) * ENNReal.ofReal (R z) +
            ENNReal.ofReal (C * E)) ∂halfPlaneArea := by
        apply lintegral_congr
        intro z
        rw [ENNReal.ofReal_add (mul_nonneg h2Q (hR0 z)) hCE,
          ENNReal.ofReal_mul h2Q]
      _ = _ := by
        rw [lintegral_add_left
          (f := fun z : ℍ => ENNReal.ofReal (2 * Q) * ENNReal.ofReal (R z))
          (measurable_const.mul hRm) (fun _ : ℍ => ENNReal.ofReal (C * E)),
          lintegral_const_mul _ hRm, setLIntegral_const]
  have hfull :
      (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (z.im ^ 2 *
        ∑ x : OriginalGroup n,
          Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea) ≤
        ENNReal.ofReal (2 * (C * E + (D / Y) * Q)) := by
    calc
      _ ≤ _ := hbound
      _ ≤ ENNReal.ofReal (2 * Q) * ENNReal.ofReal (D / Y) +
          ENNReal.ofReal (C * E) * 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hRI (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Q)))
          (mul_le_mul_of_nonneg_left modular_area_le_two (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (C * E)))
      _ = _ := by
        rw [← ENNReal.ofReal_mul h2Q,
          show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul hCE,
          ← ENNReal.ofReal_add (mul_nonneg h2Q hDY) (mul_nonneg hCE (by norm_num))]
        congr 1
        ring
  calc
    _ = (1 / 2 : ℝ≥0∞) * ∫⁻ z in ModularGroup.fd,
        ENNReal.ofReal (z.im ^ 2 * ∑ x : OriginalGroup n,
          Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea :=
      actualCandidate_dirichlet_integral_sum n Y hY f
    _ ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * (C * E + (D / Y) * Q)) :=
      mul_le_mul_of_nonneg_left hfull (zero_le : (0 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞))
    _ = _ := by
      dsimp only [E, Q]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
      norm_num
      rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

/-- SAME constants give the geometric bound and the REAL original Hilbert bound. -/
theorem exists_actual_joint_energy_transfer_constants :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y : ℝ) (hY : 4 ≤ Y), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (f : OriginalGroup n → ℝ),
        (dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
          (actualCandidate_smoothScalar n Y hY f).differentiable ≤
          ENNReal.ofReal (C * rawEnergy (reducedList (n + 1)) f +
            (D / Y) * ∑ x : OriginalGroup n, (f x) ^ 2)) ∧
        ‖gradientProjection _ (actualHilbert n Y hY f)‖ ^ 2 ≤
          C * rawEnergy (reducedList (n + 1)) f +
            (D / Y) * ∑ x : OriginalGroup n, (f x) ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := exists_actual_dirichlet_transfer_constants
  refine ⟨D, hD, ?_⟩
  intro Y hY
  obtain ⟨C, hC, henergy⟩ := hbound Y hY
  refine ⟨C, hC, ?_⟩
  intro n f
  refine ⟨henergy n f, ?_⟩
  have hnonneg : 0 ≤ C * rawEnergy (reducedList (n + 1)) f +
      (D / Y) * ∑ x : OriginalGroup n, (f x) ^ 2 :=
    add_nonneg (mul_nonneg hC (rawEnergy_nonneg _ _))
      (mul_nonneg (div_nonneg hD (by linarith))
        (Finset.sum_nonneg (fun x _ => sq_nonneg (f x))))
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  rw [actualHilbert_gradient_norm_sq_eq_dirichlet n Y hY f]
  exact henergy n f

end
end GraphInterpolation.ConcreteTransferEnergyV1
