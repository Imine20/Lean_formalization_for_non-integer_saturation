import InitialGap.ActualFiniteSmoothPretrace
import InitialGap.PrincipalUniformCompactMass

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators ContDiff
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016 SphericalMultiplier20261016 CompactContinuation20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalUniformCompactMass20261016

/-- The accepted actual compact diagonal bound really is finite. -/
lemma compactBundleDiagonal_finite (D : ℝ) (hD : 0 ≤ D) (N : ℕ) [NeZero N]
    (hN : 3 ≤ N) {R : ℝ} (hR : 0 ≤ R) : compactBundleDiagonal N D R ≠ ⊤ := by
  obtain ⟨C, _hC, hb⟩ := actual_compact_quotient_diagonal D hD 1 (by norm_num)
  have hbound := hb N hN R hR
  rw [compactBundle_quotientDiagonal] at hbound
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simp))
        (compactBase_area_ne_top D)) ENNReal.ofReal_ne_top) hbound

/-- One radius before all energy thresholds, and a positive mass constant before
all levels. Integration uses the actual closed-cell bundle and all original cosets. -/
theorem exists_uniform_finite_smooth_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 < s → s < 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothEigenfamily N ι s,
          ENNReal.ofReal ((t.card : ℝ) * c * (cutoffTransform R s)^2) ≤
            compactBundleDiagonal N D R := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_low_energy_compact_mass
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hmass⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ V
  have hv (i : ι) : c ≤ ∫ q, ((V.representative i).descent q)^2
      ∂compactBundleMeasure N D := by
    have h := hmass N (V.vector i) (V.scalar_mass_one i)
      (by rw [V.gradient_energy]; exact hsδ)
    convert h using 1
    apply integral_congr_ae
    filter_upwards [V.compact_agreement D i] with q hq
    rw [hq]
  have hi (i : ι) : Integrable
      (fun q => (cutoffTransform R s)^2 * ((V.representative i).descent q)^2)
      (compactBundleMeasure N D) := (V.compact_square_integrable D i).const_mul _
  have hsum : (t.card : ℝ) * c * (cutoffTransform R s)^2 ≤
      ∫ q, ∑ i ∈ t, (cutoffTransform R s)^2 * ((V.representative i).descent q)^2
        ∂compactBundleMeasure N D := by
    rw [integral_finset_sum _ (fun i _ => hi i)]
    calc
      _ = ∑ i ∈ t, (cutoffTransform R s)^2 * c := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)
  calc
    _ ≤ ENNReal.ofReal (∫ q, ∑ i ∈ t,
        (cutoffTransform R s)^2 * ((V.representative i).descent q)^2
        ∂compactBundleMeasure N D) := ENNReal.ofReal_le_ofReal hsum
    _ = ∫⁻ q, ENNReal.ofReal (∑ i ∈ t,
        (cutoffTransform R s)^2 * ((V.representative i).descent q)^2)
        ∂compactBundleMeasure N D := by
      apply ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ (fun i _ => hi i))
      exact Filter.Eventually.of_forall (fun q => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ ∫⁻ q, quotientDiagonal N R q ∂compactBundleMeasure N D := by
      apply lintegral_mono
      intro q
      exact (ENNReal.ofReal_le_ofReal (V.pointwise_pretrace hs0 hs1 hR t q)).trans
        ENNReal.ofReal_toReal_le
    _ = _ := compactBundle_quotientDiagonal N D R

/-- Real finite-dimensional pretrace; finiteness is proved before taking toReal. -/
theorem exists_uniform_finite_smooth_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 < s → s < 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothEigenfamily N ι s,
          (t.card : ℝ) * c * (cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_finite_smooth_pretrace
  refine ⟨D, hD, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨c, hc, hb⟩ := hm δ hδ0 hδ
  refine ⟨c, hc, ?_⟩
  intro N _ _ ι t s R hs0 hs1 hR hsδ V
  have h := ENNReal.toReal_mono (compactBundleDiagonal_finite D hD N Fact.out hR)
    (hb N t hs0 hs1 hR hsδ V)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- A fixed threshold and a natural Fin d family: D and c are chosen before N
and d. This is a finite-family theorem, without a finite-dimensional whole HG. -/
theorem exists_uniform_sixteenth_finite_smooth_pretrace_real :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (d : ℕ) {s R : ℝ},
        0 < s → s < 1 → 0 ≤ R → s*(1-s) ≤ 1/16 →
        ∀ V : SmoothEigenfamily N (Fin d) s,
          (d : ℝ) * c * (cutoffTransform R s)^2 ≤
            (compactBundleDiagonal N D R).toReal := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_finite_smooth_pretrace_real
  obtain ⟨c, hc, hb⟩ := hm (1/16) (by norm_num) (by norm_num)
  refine ⟨D, hD, c, hc, ?_⟩
  intro N _ _ d s R hs0 hs1 hR hsδ V
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hb N (Finset.univ : Finset (Fin d)) hs0 hs1 hR hsδ V

/-- Direct arithmetic composite, with the original literal index/2 normalization. -/
theorem exists_uniform_finite_smooth_arithmetic_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ {ι : Type} (t : Finset ι) {s R : ℝ}, 0 < s → s < 1 → 0 ≤ R →
        s*(1-s) ≤ δ → ∀ V : SmoothEigenfamily N ι s,
          ENNReal.ofReal ((t.card : ℝ) * c * (cutoffTransform R s)^2) ≤
            (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
              halfPlaneArea (compactBase D) *
              ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ))) := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_finite_smooth_pretrace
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
