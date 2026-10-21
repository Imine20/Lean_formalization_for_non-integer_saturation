import InitialGap.Convolution

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

/-- The L2 feature is constructed from the actual finite radial row. -/
def rowL2 (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    Lp ℝ 2 (principalBundleMeasure N) :=
  (realRow_memLp N hR z 2).toLp (realRow N R z)

lemma rowL2_ae (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    rowL2 N hR z =ᵐ[principalBundleMeasure N] realRow N R z :=
  (realRow_memLp N hR z 2).coeFn_toLp

/-- The actual periodized overlap IS the actual L2 Gram kernel. -/
theorem actual_Gram_identity (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    inner ℝ (rowL2 N hR z) (rowL2 N hR w) = (overlap N R z w).toReal := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    _ = ∫ q, realRow N R z q * realRow N R w q ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [rowL2_ae N hR z, rowL2_ae N hR w] with q hz hw
      rw [hz,hw,mul_comm]
    _ = _ := by
      simp only [realRow, ← ENNReal.toReal_mul]
      have hreal := integral_toReal (μ := principalBundleMeasure N)
        ((automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _).mul
          (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _)).aemeasurable
        (Filter.Eventually.of_forall (fun q => lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (automorphicCutoff_ne_top N hR z q)
            (automorphicCutoff_ne_top N hR w q))))
      simp only [Pi.mul_apply] at hreal
      rw [hreal, cutoff_overlap_unfold]

/-- Diagonal mass and the L2 norm are literally the same for these rows. -/
theorem actual_diagonal (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    ‖rowL2 N hR z‖^2 = (overlap N R z z).toReal := by
  rw [← real_inner_self_eq_norm_sq, actual_Gram_identity]

/-- Sharper L2 estimate obtained by genuine nonnegative unfolding. -/
theorem actual_L2_bound (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    ‖rowL2 N hR z‖^2 ≤
      (∫⁻ x, cutoffSeed R z x ∂halfPlaneArea).toReal * rowBound N R z := by
  rw [actual_diagonal]
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (cutoff_seed_integral_ne_top hR z) (by simp))
    (overlap_bound N hR z z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hh

/-- Finite pretrace/Bessel diagonal bound for THESE actual radial rows. -/
theorem actual_row_Bessel (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R)
    {ι : Type*} (s : Finset ι) (v : ι → Lp ℝ 2 (principalBundleMeasure N))
    (hv : Orthonormal ℝ v) (z : ℍ) :
    ∑ i ∈ s, ‖∫ q, v i q * realRow N R z q ∂principalBundleMeasure N‖^2 ≤
      (overlap N R z z).toReal := by
  have he (i : ι) :
      (∫ q, v i q * realRow N R z q ∂principalBundleMeasure N) =
      ∫ q, v i q * rowL2 N hR z q ∂principalBundleMeasure N := by
    apply integral_congr_ae
    filter_upwards [rowL2_ae N hR z] with q hq
    rw [hq]
  simp_rw [he]
  rw [← actual_diagonal]
  exact quotient_L2_finite_Bessel N s v hv (rowL2 N hR z)

/-- Positivity for finite quadratic forms of the actual periodized overlap. -/
theorem actual_overlap_positive (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R)
    {ι : Type*} (s : Finset ι) (z : ι → ℍ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i*c j*(overlap N R (z i) (z j)).toReal := by
  have hh : 0 ≤ inner ℝ (∑ i ∈ s, c i • rowL2 N hR (z i))
      (∑ i ∈ s, c i • rowL2 N hR (z i)) := real_inner_self_nonneg
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    actual_Gram_identity] at hh
  rw [Finset.sum_comm] at hh
  simpa only [mul_assoc, mul_left_comm] using hh

end
end InitialGap.RadialRows20261016
