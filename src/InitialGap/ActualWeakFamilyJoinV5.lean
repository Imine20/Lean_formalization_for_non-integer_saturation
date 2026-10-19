import InitialGap.ActualSmoothApproximationV6
import InitialGap.ActualApproximableFinitePretraceV4

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 WeakPretraceLimit20261016

/-- The original all-Hilbert-domain weak equation implies the actual self-energy
identity, without any assumption about regularized outputs in the graph domain. -/
lemma original_weak_energy_self {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) (lam : ℝ)
    (hw : ∀ y : HilbertDomain N, energyBilinear N x y =
      lam * inner ℝ (scalarInclusion N x) (scalarInclusion N y)) :
    energyBilinear N x x = lam * ‖scalarInclusion N x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using hw x

/-- Concrete join for the actual normalized regularizer. The SAME-lambda PDE
premise below is the precise still-open parent; this is not the final weak theorem.
There are no supplied convergence, coefficient, Bessel or mass certificates. -/
def actualWeakFamilyApproximation {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    {ι : Type*} {s : ℝ} (v : ι → HilbertDomain N)
    (hon : Orthonormal ℝ (fun i => scalarInclusion N (v i)))
    (hw : ∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
      s*(1-s)*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y))
    (hpde : ∀ i n (z : ℍ),
      hyperbolicLaplacian (actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient z =
        s*(1-s)*(actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient
          (z.re,z.im)) : SmoothlyApproximatedFamily N ι s where
  vector := v
  orthonormal := hon
  energy i := original_weak_energy_self (v i) (s*(1-s)) (hw i)
  approximant i := actualApproximation N (scalarInclusion N (v i))
  representative i := actualSmoothApproximation N (scalarInclusion N (v i))
  strong i := actualApproximation_strong N (scalarInclusion N (v i))
  agreement i := actualSmoothApproximation_agreement N (scalarInclusion N (v i))
  equation := hpde

/-- Original weak coefficients, conditional only on the explicitly identified
actual smooth-output PDE parent, in the currently proved closed spectral range. -/
theorem actual_weak_coefficient_ae_of_output_pde
    {N : ℕ} [NeZero N] [Fact (3 ≤ N)] {s R : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R) (x : HilbertDomain N)
    (hpde : ∀ n (z : ℍ),
      hyperbolicLaplacian (actualSmoothApproximation N (scalarInclusion N x) n).ambient z =
        s*(1-s)*(actualSmoothApproximation N (scalarInclusion N x) n).ambient (z.re,z.im)) :
    ∀ᵐ q ∂principalBundleMeasure N,
      (∫ p, scalarInclusion N x p *
        RadialRows20261016.realRow N R (Quotient.out q) p ∂principalBundleMeasure N) =
      cutoffTransform R s * scalarInclusion N x q := by
  exact sharp_coefficient_limit_ae hs0 hs1 hR
    (actualSmoothApproximation N (scalarInclusion N x))
    (actualApproximation_strong N (scalarInclusion N x))
    (actualSmoothApproximation_agreement N (scalarInclusion N x)) hpde

/-- All approximation fields are instantiated with the actual regularizer.
The output PDE is still a transparent natural hypothesis, so this theorem is
explicitly conditional and is not delivered as the original weak-family target. -/
theorem exists_uniform_actual_weak_pretrace_of_output_pde :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          s*(1-s)*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
        (∀ i n (z : ℍ),
          hyperbolicLaplacian
            (actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient z =
          s*(1-s)*(actualSmoothApproximation N (scalarInclusion N (v i)) n).ambient
            (z.re,z.im)) →
        (t.card : ℝ)*c*(cutoffTransform R s)^2 ≤
          (CompactContinuation20261016.compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_pretrace_real
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ v hon hw hpde
  exact hb N t hs0 hs1 hR hsδ (actualWeakFamilyApproximation v hon hw hpde)

end InitialGap.FinitePretrace20261016
