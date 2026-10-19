import GraphInterpolation.ConcreteBundleDensityV1
import GraphInterpolation.ConcreteNormLowerV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exact original Dirichlet energy as a full finite-group coordinate integral

SOURCE_ONLY_NOT_COMPILED. The actual principal bundle measure contributes its
central factor1/2. The actual full integral quotient is reindexed through its
proved reduction equivalence at modulus3^(n+1); no projective quotient or
probability normalization is substituted. Measurability follows from the
actual smooth scalar lift. All local energy densities and gradients are the
original ones, not input certificates. No quantitative energy bound or gap.
-/
namespace GraphInterpolation.ConcreteBundleIntegralV1
open Set UpperHalfPlane MeasureTheory InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalCompactEnergy20261016 InitialGap.PrincipalInvariantEnergy20261016
open InitialGap.PrincipalChartMeasure20261016
open GraphInterpolation.ConcreteFirstLemmasV2 GraphInterpolation.ConcreteNormLowerV1
open GraphInterpolation.ConcreteHGMembershipV1 GraphInterpolation.ConcreteGradientExpansionV1
open GraphInterpolation.ConcreteBundleDensityV1
open scoped MatrixGroups ENNReal BigOperators
noncomputable section
local instance modulusNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- The ACTUAL energy integrand on each right-translated lift is measurable. -/
theorem actualGradient_energy_measurable (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    Measurable (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 * Complex.normSq (actualGradientY n Y f z))) := by
  have hc : Continuous (fun z : ℍ => z.im ^ 2 * Complex.normSq (actualGradientY n Y f z)) := by
    simpa only [liftedEnergy, actualGradientY, InitialGap.PrincipalHyperbolicDifferential20261016.cotangentNormSq]
      using liftedEnergy_continuous (3 ^ (n + 1)) (actualCandidate n Y f)
        (actualCandidate_smoothScalar n Y hY f)
  exact ENNReal.measurable_ofReal.comp hc.measurable

/-- Exact full-group finite sum, including the central1/2 of the original measure. -/
theorem actualCandidate_dirichlet_finite_sum (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
      (actualCandidate_smoothScalar n Y hY f).differentiable =
      (1 / 2 : ℝ≥0∞) * ∑ x : OriginalGroup n,
        ∫⁻ z in ModularGroup.fd, ENNReal.ofReal
          (z.im ^ 2 * Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea := by
  classical
  letI : BorelSpace (PrincipalSurface (3 ^ (n + 1))) := principalSurface_borelSpace _
  have hm : Measurable (fun q => ENNReal.ofReal
      (energyDensity (3 ^ (n + 1)) (actualCandidate n Y f)
        (actualCandidate_smoothScalar n Y hY f).differentiable q)) :=
    ENNReal.measurable_ofReal.comp
      (energyDensity_continuous _ _ (actualCandidate_smoothScalar n Y hY f)).measurable
  rw [dirichletEnergy, principalBundle_lintegral _ _ hm]
  simp_rw [actualCandidate_bundle_density n Y hY f, sheetGradientY_eq_right_translate]
  congr 1
  let G : OriginalGroup n → ℝ≥0∞ := fun x =>
    ∫⁻ z in ModularGroup.fd, ENNReal.ofReal
      (z.im ^ 2 * Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea
  have h := Equiv.sum_comp (originalQuotientEquiv n).toEquiv G
  change (∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)),
    G (originalQuotientEquiv n c)) = ∑ x : OriginalGroup n, G x at h
  simpa only [originalQuotientEquiv_out] using h

/-- The exact original energy is one actual finite-gradient sum inside the canonical integral. -/
theorem actualCandidate_dirichlet_integral_sum (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    dirichletEnergy (3 ^ (n + 1)) (actualCandidate n Y f)
      (actualCandidate_smoothScalar n Y hY f).differentiable =
      (1 / 2 : ℝ≥0∞) * ∫⁻ z in ModularGroup.fd,
        ENNReal.ofReal (z.im ^ 2 * ∑ x : OriginalGroup n,
          Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ∂halfPlaneArea := by
  classical
  rw [actualCandidate_dirichlet_finite_sum n Y hY f]
  rw [← lintegral_finset_sum Finset.univ
    (fun x _ => actualGradient_energy_measurable n Y hY (fun u => f (u * x)))]
  congr 1
  apply lintegral_congr
  intro z
  rw [Finset.mul_sum]
  exact (ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (sq_nonneg z.im) (Complex.normSq_nonneg _))).symm

end
end GraphInterpolation.ConcreteBundleIntegralV1
