import InitialGap.ActualWeakFamilyJoinV5
import InitialGap.ActualSpectralParameterV1

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 WeakPretraceLimit20261016 CompactContinuation20261016

/-- The original full lambda range, including zero. Only the actual output PDE
parent remains explicit. This conditional intermediate does not complete the
original arbitrary weak-family target. -/
theorem exists_uniform_original_lambda_pretrace_of_output_pde :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {lam R : ℝ}, 0 ≤ lam → lam ≤ δ → 0 ≤ R →
        ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          lam*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
        (∀ i n (z : ℍ),
          hyperbolicLaplacian
            (actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient z =
          lam*(actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient (z.re,z.im)) →
        ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*(1-s)=lam ∧
          (t.card : ℝ)*c*(cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_actual_weak_pretrace_of_output_pde
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t lam R hlam hld hR v hon hw hpde
  obtain ⟨s, hs0, hs1, hsl⟩ := original_low_energy_parameter hlam (hld.trans_lt hδ)
  refine ⟨s, hs0, hs1, hsl, ?_⟩
  apply hb N t hs0.le hs1 hR (by simpa only [hsl] using hld) v hon
  · intro i y
    simpa only [hsl] using hw i y
  · intro i n z
    simpa only [hsl] using hpde i n z

end InitialGap.FinitePretrace20261016
