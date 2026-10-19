import InitialGap.ActualFiniteCompactAggregation
import InitialGap.ActualSharpCoefficientLimitV5

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal MatrixGroups BigOperators ContDiff Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016 SphericalMultiplier20261016 CompactContinuation20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalUniformCompactMass20261016

/-- AE coefficient identities can be intersected for a finite original L2 family.
This is an intermediate Bessel lemma, not the weak-to-classical parent. -/
theorem finite_pretrace_of_ae_coefficients {N : ℕ} [NeZero N]
    {ι : Type*} (t : Finset ι) (v : ι → Lp ℝ 2 (principalBundleMeasure N))
    (hv : Orthonormal ℝ v) {R : ℝ} (hR : 0 ≤ R) (T : ℝ)
    (hc : ∀ i, ∀ᵐ q ∂principalBundleMeasure N,
      (∫ p, v i p * realRow N R (Quotient.out q) p ∂principalBundleMeasure N) = T*v i q) :
    ∀ᵐ q ∂principalBundleMeasure N,
      ∑ i ∈ t, T^2*(v i q)^2 ≤ (quotientDiagonal N R q).toReal := by
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => hc i)] with q hq
  have hb := actual_row_Bessel N hR t v hv (Quotient.out q)
  have he : (∑ i ∈ t, ‖∫ p, v i p * realRow N R (Quotient.out q) p
      ∂principalBundleMeasure N‖^2) = ∑ i ∈ t, T^2*(v i q)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hq i hi]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  rw [he] at hb
  have hout : principalProjection N (Quotient.out q) = q := Quotient.out_eq q
  simpa only [← quotientDiagonal_projection, hout] using hb

/-- Square integrability on the genuine closed-cell compact bundle follows from
original L2 and the proved domination of measures. -/
lemma original_compact_square_integrable {N : ℕ} [NeZero N] (D : ℝ)
    (v : Lp ℝ 2 (principalBundleMeasure N)) :
    Integrable (fun q => (v q)^2) (compactBundleMeasure N D) := by
  have h : Integrable (fun q => (v q)^2) (principalBundleMeasure N) := by
    simpa only [RCLike.inner_apply, conj_trivial, pow_two] using
      (L2.integrable_inner (𝕜 := ℝ) v v)
  exact h.mono_measure (compactBundleMeasure_le_principal N D)

/-- Integration helper on original HG vectors. The AE pretrace premise is an
explicit intermediate, to be discharged by the limit theorem and actual parents. -/
theorem integrate_original_finite_pretrace {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    {ι : Type*} (t : Finset ι) (v : ι → HilbertDomain N) (D c T R : ℝ)
    (hmass : ∀ i, c ≤ ∫ q, (scalarInclusion N (v i) q)^2 ∂compactBundleMeasure N D)
    (hb : ∀ᵐ q ∂principalBundleMeasure N,
      ∑ i ∈ t, T^2*(scalarInclusion N (v i) q)^2 ≤ (quotientDiagonal N R q).toReal) :
    ENNReal.ofReal ((t.card : ℝ)*c*T^2) ≤ compactBundleDiagonal N D R := by
  have hi (i : ι) : Integrable (fun q => T^2*(scalarInclusion N (v i) q)^2)
      (compactBundleMeasure N D) := (original_compact_square_integrable D _).const_mul _
  have hl : (t.card : ℝ)*c*T^2 ≤
      ∫ q, ∑ i ∈ t, T^2*(scalarInclusion N (v i) q)^2 ∂compactBundleMeasure N D := by
    rw [integral_finset_sum _ (fun i _ => hi i)]
    calc
      _ = ∑ i ∈ t, T^2*c := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hmass i) (sq_nonneg _)
  calc
    _ ≤ ENNReal.ofReal (∫ q, ∑ i ∈ t,
        T^2*(scalarInclusion N (v i) q)^2 ∂compactBundleMeasure N D) :=
      ENNReal.ofReal_le_ofReal hl
    _ = ∫⁻ q, ENNReal.ofReal (∑ i ∈ t, T^2*(scalarInclusion N (v i) q)^2)
        ∂compactBundleMeasure N D := by
      apply ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ (fun i _ => hi i))
      exact Filter.Eventually.of_forall (fun q => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ ∫⁻ q, quotientDiagonal N R q ∂compactBundleMeasure N D := by
      apply lintegral_mono_ae
      filter_upwards [hb.filter_mono (ae_mono (compactBundleMeasure_le_principal N D))]
        with q hq
      exact (ENNReal.ofReal_le_ofReal hq).trans ENNReal.ofReal_toReal_le
    _ = _ := compactBundle_quotientDiagonal N D R

end InitialGap.FinitePretrace20261016
