import InitialGap.CompactDiagonal

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CompactContinuation20261016
open AnalyticDensity20261016 PositiveKernel20261016 RadialRows20261016
open SharpKernelCount20261016
noncomputable section

/-- Actual normality, for every level including zero. -/
theorem principal_conjugate_mem (N : ℕ) (g : IntegralGroup)
    (h : CongruenceSubgroup.Gamma N) : g⁻¹ * h.val * g ∈ CongruenceSubgroup.Gamma N := by
  simpa using (CongruenceSubgroup.Gamma_normal N).conj_mem h.val h.property g⁻¹

/-- Reindexes every principal element; no element is discarded. -/
def principalConjugation (N : ℕ) (g : IntegralGroup) :
    CongruenceSubgroup.Gamma N ≃ CongruenceSubgroup.Gamma N where
  toFun h := ⟨g⁻¹ * h.val * g, principal_conjugate_mem N g h⟩
  invFun h := ⟨g * h.val * g⁻¹, by
    simpa using principal_conjugate_mem N g⁻¹ h⟩
  left_inv h := by apply Subtype.ext; simp [mul_assoc]
  right_inv h := by apply Subtype.ext; simp [mul_assoc]

lemma conjugation_action (N : ℕ) (g : IntegralGroup)
    (h : CongruenceSubgroup.Gamma N) (w : ℍ) :
    g • (principalConjugation N g h • w) = h • (g • w) := by
  change g • ((g⁻¹ * h.val * g) • w) = h.val • (g • w)
  simp only [mul_smul, smul_inv_smul]

theorem periodKernel_ambient (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (g : IntegralGroup) (z w : ℍ) :
    periodKernel N k (g • z) (g • w) = periodKernel N k z w := by
  have he (h : CongruenceSubgroup.Gamma N) :
      k (g • z) (h • (g • w)) = k z (principalConjugation N g h • w) := by
    rw [← conjugation_action N g h w, hk]
  unfold periodKernel
  simp_rw [he]
  exact (principalConjugation N g).tsum_eq (fun h => k z (h • w))

theorem cutoff_periodKernel_ambient (N : ℕ) (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    periodKernel N (cutoffSeed R) (g • z) (g • w) = periodKernel N (cutoffSeed R) z w :=
  periodKernel_ambient N _ (cutoffSeed_invariant R) g z w

theorem seedOverlap_ambient (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    seedOverlap R (g • z) (g • w) = seedOverlap R z w := by
  have h := (action_area_preserving g).lintegral_comp
    ((cutoffSeed_measurable R (g • z)).mul (cutoffSeed_measurable R (g • w)))
  simpa only [seedOverlap, Pi.mul_apply, cutoffSeed_invariant] using h.symm

theorem overlap_ambient (N : ℕ) (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    overlap N R (g • z) (g • w) = overlap N R z w := by
  have he (h : CongruenceSubgroup.Gamma N) :
      seedOverlap R (g • z) (h • (g • w)) =
        seedOverlap R z (principalConjugation N g h • w) := by
    rw [← conjugation_action N g h w, seedOverlap_ambient]
  change (∑' h : CongruenceSubgroup.Gamma N, seedOverlap R (g • z) (h • (g • w))) = _
  simp_rw [he]
  exact (principalConjugation N g).tsum_eq (fun h => seedOverlap R z (h • w))

end
end InitialGap.CompactContinuation20261016
