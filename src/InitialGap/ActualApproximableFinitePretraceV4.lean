import InitialGap.ActualAEFiniteMassV6

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal MatrixGroups BigOperators ContDiff Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016 SphericalMultiplier20261016 CompactContinuation20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalUniformCompactMass20261016

/-- Transparent approximation data. This is an intermediate until the actual
regularizer smoothness and same-lambda PDE parents discharge its fields. No
coefficient, Bessel, mass, rank or weak-regularity conclusion is a field. -/
structure SmoothlyApproximatedFamily (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (ι : Type*) (s : ℝ) where
  vector : ι → HilbertDomain N
  orthonormal : Orthonormal ℝ (fun i => scalarInclusion N (vector i))
  energy : ∀ i, energyBilinear N (vector i) (vector i) =
    s*(1-s)*‖scalarInclusion N (vector i)‖^2
  approximant : ι → ℕ → Lp ℝ 2 (principalBundleMeasure N)
  representative : ι → ℕ → SmoothInvariant N
  strong : ∀ i, Tendsto (approximant i) atTop (𝓝 (scalarInclusion N (vector i)))
  agreement : ∀ i n, (approximant i n : PrincipalSurface N → ℝ)
    =ᵐ[principalBundleMeasure N] (representative i n).descent
  equation : ∀ i n (x : ℍ), hyperbolicLaplacian (representative i n).ambient x =
    s*(1-s)*(representative i n).ambient (x.re,x.im)

variable {N : ℕ} [NeZero N] [Fact (3 ≤ N)] {ι : Type*} {s R : ℝ}

theorem SmoothlyApproximatedFamily.ae_pretrace (V : SmoothlyApproximatedFamily N ι s)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R) (t : Finset ι) :
    ∀ᵐ q ∂principalBundleMeasure N,
      ∑ i ∈ t, (cutoffTransform R s)^2*(scalarInclusion N (V.vector i) q)^2 ≤
        (quotientDiagonal N R q).toReal := by
  apply finite_pretrace_of_ae_coefficients t _ V.orthonormal hR
  intro i
  exact sharp_coefficient_limit_ae hs0 hs1 hR (V.representative i)
    (V.strong i) (V.agreement i) (V.equation i)

lemma SmoothlyApproximatedFamily.scalar_mass_one
    (V : SmoothlyApproximatedFamily N ι s) (i : ι) :
    ‖scalarInclusion N (V.vector i)‖^2 = 1 := by
  rw [V.orthonormal.norm_eq_one i]
  norm_num

lemma SmoothlyApproximatedFamily.gradient_energy
    (V : SmoothlyApproximatedFamily N ι s) (i : ι) :
    ‖gradientProjection N (V.vector i)‖^2 = s*(1-s) := by
  have he := V.energy i
  change inner ℝ (gradientProjection N (V.vector i)) (gradientProjection N (V.vector i)) = _ at he
  rw [real_inner_self_eq_norm_sq, V.scalar_mass_one, mul_one] at he
  exact he

/-- Uniform actual compact mass is applied to ORIGINAL vectors, never to the
regularized outputs. D precedes all levels and all energy thresholds. -/
theorem exists_uniform_approximable_finite_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothlyApproximatedFamily N ι s,
          ENNReal.ofReal ((t.card : ℝ)*c*(cutoffTransform R s)^2) ≤
            compactBundleDiagonal N D R := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_low_energy_compact_mass
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hmass⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ V
  apply integrate_original_finite_pretrace t V.vector D c (cutoffTransform R s) R
  · intro i
    exact hmass N (V.vector i) (V.scalar_mass_one i)
      (by rw [V.gradient_energy]; exact hsδ)
  · exact V.ae_pretrace hs0 hs1 hR t

/-- Diagonal finiteness is derived before any toReal comparison. -/
theorem exists_uniform_approximable_finite_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothlyApproximatedFamily N ι s,
          (t.card : ℝ)*c*(cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_pretrace
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ V
  have h := ENNReal.toReal_mono (compactBundleDiagonal_finite D hD N Fact.out hR)
    (hb N t hs0 hs1 hR hsδ V)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem exists_uniform_sixteenth_approximable_finite_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (d : ℕ) {s R : ℝ},
        0 ≤ s → s ≤ 1 → 0 ≤ R → s*(1-s) ≤ 1/16 →
        ∀ V : SmoothlyApproximatedFamily N (Fin d) s,
          (d : ℝ)*c*(cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_pretrace_real
  obtain ⟨c, hc, hb⟩ := hm (1/16) (by norm_num) (by norm_num)
  refine ⟨D, hD, c, hc, ?_⟩
  intro N _ _ d s R hs0 hs1 hR hsδ V
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hb N (Finset.univ : Finset (Fin d)) hs0 hs1 hR hsδ V

/-- The arithmetic upper bound retains the original full coset count and index/2. -/
theorem exists_uniform_approximable_finite_arithmetic_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothlyApproximatedFamily N ι s,
          ENNReal.ofReal ((t.card : ℝ)*c*(cutoffTransform R s)^2) ≤
            (1/2 : ℝ≥0∞)*Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)*
              halfPlaneArea (compactBase D)*
              ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ))) := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_approximable_finite_pretrace
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hu⟩ := actual_compact_quotient_diagonal D hD ε hε
  refine ⟨C, hC, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ V
  exact (hb N t hs0 hs1 hR hsδ V).trans
    (by simpa only [compactBundle_quotientDiagonal] using hu N Fact.out R hR)

end InitialGap.FinitePretrace20261016
