import InitialGap.FiniteRows
import InitialGap.SeedArea

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

lemma cutoffSeed_le_one (R : ℝ) (z w : ℍ) : cutoffSeed R z w ≤ 1 := by
  change (if pointPair z w ≤ R then (1 : ℝ≥0∞) else 0) ≤ 1
  split_ifs <;> simp

/-- A sharp unfolding bound uses seed area, not total quotient area. -/
theorem overlap_bound (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    overlap N R z w ≤ (∫⁻ x, cutoffSeed R z x ∂halfPlaneArea) * rowBound N R w := by
  rw [← cutoff_overlap_unfold]
  calc
    _ ≤ ∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N z) q * (rowBound N R w : ℝ≥0∞) ∂principalBundleMeasure N :=
      lintegral_mono (fun q => mul_le_mul_right (automorphicCutoff_le N hR w q) _)
    _ = _ := by
      rw [lintegral_mul_const _
        (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _),
        automorphicKernel_unfold N _ _ (cutoffSeed_measurable R)]

lemma overlap_ne_top (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    overlap N R z w ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (cutoff_seed_integral_ne_top hR z) (by simp))
    (overlap_bound N hR z w)

lemma seed_product_ne_top {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    (∫⁻ x, cutoffSeed R z x * cutoffSeed R w x ∂halfPlaneArea) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (cutoff_seed_integral_ne_top hR z)
  apply lintegral_mono
  intro x
  simpa using mul_le_mul_right (cutoffSeed_le_one R w x) (cutoffSeed R z x)

/-- Actual nonnegative unfolding gives the exact L1 mass of the real row. -/
theorem realRow_L1_unfold (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    (∫ q, realRow N R z q ∂principalBundleMeasure N) =
      (∫⁻ x, cutoffSeed R z x ∂halfPlaneArea).toReal := by
  simp only [realRow]
  rw [integral_toReal
    (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _).aemeasurable
    (Filter.Eventually.of_forall (fun q => lt_top_iff_ne_top.mpr
      (automorphicCutoff_ne_top N hR z q))),
    automorphicKernel_unfold N _ _ (cutoffSeed_measurable R)]

/-- Real convolution-square identity for these finite actual cutoff rows. -/
theorem real_convolution_identity (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    (∫ q, realRow N R z q * realRow N R w q ∂principalBundleMeasure N) =
      ∑' h : CongruenceSubgroup.Gamma N,
        ∫ x, (cutoffSeed R z x).toReal * (cutoffSeed R (h • w) x).toReal ∂halfPlaneArea := by
  calc
    _ = (∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N z) q * automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N w) q ∂principalBundleMeasure N).toReal := by
      simp only [realRow, ← ENNReal.toReal_mul]
      apply integral_toReal
      · exact ((automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _).mul
          (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _)).aemeasurable
      · exact Filter.Eventually.of_forall (fun q => lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (automorphicCutoff_ne_top N hR z q)
            (automorphicCutoff_ne_top N hR w q)))
    _ = (overlap N R z w).toReal := congrArg ENNReal.toReal (cutoff_overlap_unfold N R z w)
    _ = _ := by
      rw [overlap, ENNReal.tsum_toReal_eq (fun h => seed_product_ne_top hR z (h • w))]
      apply tsum_congr
      intro h
      symm
      simp only [← ENNReal.toReal_mul]
      apply integral_toReal
      · exact ((cutoffSeed_measurable R z).mul (cutoffSeed_measurable R (h • w))).aemeasurable
      · exact Filter.Eventually.of_forall (fun x => lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (ne_top_of_le_ne_top (by simp) (cutoffSeed_le_one R z x))
            (ne_top_of_le_ne_top (by simp) (cutoffSeed_le_one R (h • w) x))))

/-- Product integrability for the actual rows follows from the finite overlap bound. -/
theorem realRow_product_integrable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    Integrable (fun q => realRow N R z q * realRow N R w q) (principalBundleMeasure N) := by
  have hm := ((automorphicKernel_section_measurable N (cutoffSeed R) (cutoffSeed_invariant R)
    (cutoffSeed_measurable R) (principalProjection N z)).mul
    (automorphicKernel_section_measurable N (cutoffSeed R) (cutoffSeed_invariant R)
    (cutoffSeed_measurable R) (principalProjection N w))).aemeasurable (μ := principalBundleMeasure N)
  have hi := integrable_toReal_of_lintegral_ne_top hm
    (show (∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
      (principalProjection N z) q * automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
      (principalProjection N w) q ∂principalBundleMeasure N) ≠ ⊤ by
      rw [cutoff_overlap_unfold]; exact overlap_ne_top N hR z w)
  simpa only [Pi.mul_apply, ENNReal.toReal_mul, realRow] using hi

end
end InitialGap.RadialRows20261016
