import InitialGap.ActualOriginalWeakFamilyFinalV4

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal MatrixGroups Topology
set_option maxHeartbeats 1000000
noncomputable section
namespace InitialGap.FinitePretrace20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 WeakPretraceLimit20261016 CompactContinuation20261016
open RadialRows20261016

/-- The original caller's actual parameter is retained. This is the coefficient
identity for an arbitrary ORIGINAL weak vector, with no supplied output PDE. -/
theorem original_weak_sharp_coefficient_ae
    {N : ℕ} [NeZero N] [Fact (3 ≤ N)] {s R : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R) (x : HilbertDomain N)
    (hw : ∀ y : HilbertDomain N, energyBilinear N x y =
      s*(1-s)*inner ℝ (scalarInclusion N x) (scalarInclusion N y)) :
    ∀ᵐ q ∂principalBundleMeasure N,
      (∫ p, scalarInclusion N x p * realRow N R (Quotient.out q) p
        ∂principalBundleMeasure N) = cutoffTransform R s * scalarInclusion N x q := by
  exact actual_weak_coefficient_ae_of_output_pde hs0 hs1 hR x
    (fun n z => original_weak_actual_approximation_equation x (s*(1-s)) hw n z)

/-- Actual family witness: every approximation/smoothness/equation field is
constructed from the actual parent declarations and the ORIGINAL weak equation. -/
def actualOriginalWeakFamily {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    {ι : Type*} {s : ℝ} (v : ι → HilbertDomain N)
    (hon : Orthonormal ℝ (fun i => scalarInclusion N (v i)))
    (hw : ∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
      s*(1-s)*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) :
    SmoothlyApproximatedFamily N ι s :=
  actualWeakFamilyApproximation (s := s) v hon hw
    (fun i n z => original_weak_actual_approximation_equation (v i) (s*(1-s)) (hw i) n z)

/-- ORIGINAL weak-family pretrace at the GIVEN spectral parameter, including s1.
Only the natural original weak family is supplied; there are no desired analytic
or approximation certificates among the premises. -/
theorem exists_uniform_original_weak_fixed_parameter_finite_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          s*(1-s)*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
        (t.card : ℝ)*c*(cutoffTransform R s)^2 ≤
          (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_pretrace_real
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ v hon hw
  exact hb N t hs0 hs1 hR hsδ (actualOriginalWeakFamily (s := s) v hon hw)

/-- The exact original index/2 ALL-coset arithmetic bound at the GIVEN parameter.
D and the positive c precede all levels and actual weak families. -/
theorem exists_uniform_original_weak_fixed_parameter_finite_arithmetic_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ v : ι → HilbertDomain N,
        Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
        (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
          s*(1-s)*inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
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
  intro N _ _ ι t s R hs0 hs1 hR hsδ v hon hw
  exact hu N t hs0 hs1 hR hsδ (actualOriginalWeakFamily (s := s) v hon hw)

#print axioms original_weak_sharp_coefficient_ae
#print axioms actualOriginalWeakFamily
#print axioms exists_uniform_original_weak_fixed_parameter_finite_pretrace_real
#print axioms exists_uniform_original_weak_fixed_parameter_finite_arithmetic_pretrace
end InitialGap.FinitePretrace20261016
