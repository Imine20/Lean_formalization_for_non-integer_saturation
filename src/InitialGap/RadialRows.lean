import InitialGap.PositiveKernel

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

lemma pointPair_symm (z w : ℍ) : pointPair z w = pointPair w z := by
  simp only [pointPair_eq, dist_comm]

lemma cutoffSeed_symm (R : ℝ) (z w : ℍ) : cutoffSeed R z w = cutoffSeed R w z := by
  simp only [cutoffSeed, radialSeed, pointPair_symm z w]

/-- The actual nonnegative overlap kernel, with all principal elements retained. -/
def overlap (N : ℕ) (R : ℝ) (z w : ℍ) : ℝ≥0∞ :=
  ∑' h : CongruenceSubgroup.Gamma N,
    ∫⁻ x, cutoffSeed R z x * cutoffSeed R (h • w) x ∂halfPlaneArea

/-- Weighted genuine unfolding and Tonelli identify the actual cutoff convolution.
No finiteness premise occurs; this equality also holds in the extended range. -/
theorem cutoff_overlap_unfold (N : ℕ) [NeZero N] (R : ℝ) (z w : ℍ) :
    (∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N z) q *
      automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N w) q ∂principalBundleMeasure N) = overlap N R z w := by
  rw [automorphicKernel_weighted_unfold N (cutoffSeed R) (cutoffSeed_invariant R)
    (cutoffSeed_measurable R) z _
    (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _)]
  simp only [automorphicKernel_projection, periodKernel]
  have he (x : ℍ) :
      (∑' h : CongruenceSubgroup.Gamma N, cutoffSeed R w (h • x)) =
      ∑' h : CongruenceSubgroup.Gamma N, cutoffSeed R (h • w) x := by
    have ht (h : CongruenceSubgroup.Gamma N) :
        cutoffSeed R w (h • x) = cutoffSeed R (h⁻¹ • w) x := by
      have hi := cutoffSeed_invariant R h.val (h⁻¹ • w) x
      change cutoffSeed R (h • (h⁻¹ • w)) (h • x) = _ at hi
      simpa only [smul_inv_smul] using hi
    simp_rw [ht]
    exact (Equiv.inv (CongruenceSubgroup.Gamma N)).tsum_eq
      (fun h : CongruenceSubgroup.Gamma N => cutoffSeed R (h • w) x)
  calc
    _ = ∫⁻ x, ∑' h : CongruenceSubgroup.Gamma N,
        cutoffSeed R z x * cutoffSeed R (h • w) x ∂halfPlaneArea := by
      apply lintegral_congr
      intro x
      rw [he, ENNReal.tsum_mul_left]
    _ = _ := lintegral_tsum (fun h => ((cutoffSeed_measurable R z).mul
      (cutoffSeed_measurable R (h • w))).aemeasurable)

lemma pointPair_nonneg (z w : ℍ) : 0 ≤ pointPair z w := by
  exact div_nonneg (sq_nonneg _) (by positivity)

lemma pointPair_zero_iff (z w : ℍ) : pointPair z w = 0 ↔ z = w := by
  unfold pointPair
  rw [div_eq_zero_iff]
  have hd : 4 * z.im * w.im ≠ 0 := by positivity
  simp only [hd, or_false, sq_eq_zero_iff, dist_eq_zero]
  constructor
  · exact UpperHalfPlane.ext
  · intro h; rw [h]

/-- At radius zero no fixed points are silently dropped. -/
lemma cutoff_zero_radius (z w : ℍ) :
    cutoffSeed 0 z w = if z = w then 1 else 0 := by
  have hh : pointPair z w ≤ 0 ↔ z = w := by
    exact ⟨fun h => (pointPair_zero_iff z w).mp (le_antisymm h (pointPair_nonneg z w)),
      fun h => le_of_eq ((pointPair_zero_iff z w).mpr h)⟩
  simp only [cutoffSeed, radialSeed, hh]

end
end InitialGap.RadialRows20261016
