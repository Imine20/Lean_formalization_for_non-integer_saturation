import InitialGap.ActualOriginalLambdaJoinV4
import InitialGap.PrincipalActualPeriodizedRowGreenNativeV5
import Auxiliary.WeakSpectralSmoothing20261016.ActualOutputLaplacianV10

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal MatrixGroups ContDiff Topology
set_option maxHeartbeats 1000000
noncomputable section
namespace InitialGap.FinitePretrace20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 WeakPretraceLimit20261016 CompactContinuation20261016
open PrincipalActualPeriodizedRowGreen20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- Final intake composition only: the genuine output-Laplacian integral and
all-HG Green theorem are imported, not redeveloped. The sole input is the
original weak equation. The normalization match uses the proved seed mass law. -/
lemma original_weak_actual_approximation_equation
    {N : ℕ} [NeZero N] [Fact (3 ≤ N)] (x : HilbertDomain N) (lam : ℝ)
    (hw : ∀ y : HilbertDomain N, energyBilinear N x y =
      lam*inner ℝ (scalarInclusion N x) (scalarInclusion N y)) (n : ℕ) (z : ℍ) :
    hyperbolicLaplacian (actualSmoothApproximation N (scalarInclusion N x) n).ambient z =
      lam*(actualSmoothApproximation N (scalarInclusion N x) n).ambient (z.re,z.im) := by
  change hyperbolicLaplacian
    (coordinateOutput N (approximationRadius_pos n) (scalarInclusion N x)) z =
    lam*coordinateOutput N (approximationRadius_pos n) (scalarInclusion N x) (z.re,z.im)
  have hseed : normalizedSeedCoordinates (approximationRadius n) z =
      actualNormalizedSeedCoordinates (approximationRadius n) z := by
    funext p
    simp only [normalizedSeedCoordinates, actualNormalizedSeedCoordinates,
      seed_mass_center (approximationRadius n) z]
  rw [coordinateOutput_laplacian_integral, hseed,
    ← actual_periodized_row_global_green N x (approximationRadius_pos n) z,
    weakEigen_kernel_test N x lam hw (approximationRadius_pos n) (principalProjection N z),
    coordinateOutput_at_halfPlane]

/-- ORIGINAL arbitrary weak families, with no smoothness, approximation, PDE,
coefficient, Gram, Bessel or compact-mass certificate among the premises.
The original zero endpoint and full subcritical lambda range are retained. -/
theorem exists_uniform_original_weak_finite_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {lam R : ℝ}, 0 ≤ lam → lam ≤ δ → 0 ≤ R →
        ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          lam*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
        ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*(1-s)=lam ∧
          (t.card : ℝ)*c*(cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_original_lambda_pretrace_of_output_pde
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t lam R hlam hld hR v hon hw
  exact hb N t hlam hld hR v hon hw
    (fun i n z => original_weak_actual_approximation_equation (v i) lam (hw i) n z)

/-- Actual arithmetic composition with every original coset and literal index/2.
Only the natural finite orthonormal original weak family is supplied. -/
theorem exists_uniform_original_weak_finite_arithmetic_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {lam R : ℝ}, 0 ≤ lam → lam ≤ δ → 0 ≤ R →
        ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          lam*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
        ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*(1-s)=lam ∧
          ENNReal.ofReal ((t.card : ℝ)*c*(cutoffTransform R s)^2) ≤
            (1/2 : ℝ≥0∞)*Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)*
              halfPlaneArea (compactBase D)*
              ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ))) := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_arithmetic_pretrace
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hu⟩ := hb ε hε
  refine ⟨C, hC, ?_⟩
  intro N _ _ ι t lam R hlam hld hR v hon hw
  obtain ⟨s, hs0, hs1, hsl⟩ := original_low_energy_parameter hlam (hld.trans_lt hδ)
  refine ⟨s, hs0, hs1, hsl, ?_⟩
  apply hu N t hs0.le hs1 hR (by simpa only [hsl] using hld)
    (actualWeakFamilyApproximation v hon
      (fun i y => by simpa only [hsl] using hw i y)
      (fun i n z => by simpa only [hsl] using
        original_weak_actual_approximation_equation (v i) lam (hw i) n z))

#print axioms original_weak_actual_approximation_equation
#print axioms exists_uniform_original_weak_finite_pretrace_real
#print axioms exists_uniform_original_weak_finite_arithmetic_pretrace
end InitialGap.FinitePretrace20261016
