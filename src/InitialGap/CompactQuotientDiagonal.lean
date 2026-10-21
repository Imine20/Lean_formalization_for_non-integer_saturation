import InitialGap.CompactBundle

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CompactContinuation20261016
open AnalyticDensity20261016 PositiveKernel20261016 RadialRows20261016
open SharpKernelCount20261016
noncomputable section
open Classical
set_option maxHeartbeats 200000

lemma halfPlaneArea_sigmaFinite : SigmaFinite halfPlaneArea := by
  let μ : Measure ℂ := volume.withDensity areaWeight
  haveI : SigmaFinite μ := by
    exact SigmaFinite.withDensity_of_ne_top' (fun z => by
      change ENNReal.ofReal (1 / z.im^2) ≠ ⊤
      exact ENNReal.ofReal_ne_top)
  refine ⟨⟨{
    set := fun n => (fun z : ℍ => (z : ℂ)) ⁻¹' spanningSets μ n
    set_mem := fun _ => Set.mem_univ _
    finite := ?_
    spanning := ?_ }⟩⟩
  · intro n
    rw [halfPlaneArea, Measure.comap_apply _ halfPlane_embedding.injective
      (fun _ ht => halfPlane_embedding.measurableSet_image.mpr ht) _
      (halfPlane_embedding.measurable (measurableSet_spanningSets μ n))]
    exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
      (measure_spanningSets_lt_top μ n)
  · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

lemma cutoffSeed_joint_measurable (R : ℝ) :
    Measurable (fun p : ℍ × ℍ => cutoffSeed R p.1 p.2) := by
  have hp : Measurable (fun p : ℍ × ℍ => pointPair p.1 p.2) := by
    simp_rw [pointPair_eq]
    exact ((Real.continuous_cosh.comp (continuous_fst.dist continuous_snd)).sub
      continuous_const).div_const 2 |>.measurable
  exact Measurable.ite (measurableSet_le hp measurable_const) measurable_const measurable_const

lemma seedOverlap_along_measurable (R : ℝ) (g : IntegralGroup) :
    Measurable (fun z : ℍ => seedOverlap R z (g • z)) := by
  letI := halfPlaneArea_sigmaFinite
  have hg : Measurable (fun p : ℍ × ℍ => (g • p.1, p.2)) :=
    ((action_measurable g).comp measurable_fst).prodMk measurable_snd
  have hf := (cutoffSeed_joint_measurable R).mul ((cutoffSeed_joint_measurable R).comp hg)
  change Measurable (fun z : ℍ => ∫⁻ x, cutoffSeed R z x * cutoffSeed R (g • z) x ∂halfPlaneArea)
  exact hf.lintegral_prod_right'

lemma overlap_diagonal_measurable (N : ℕ) (R : ℝ) :
    Measurable (fun z : ℍ => overlap N R z z) := by
  exact Measurable.ennreal_tsum (fun h : CongruenceSubgroup.Gamma N =>
    seedOverlap_along_measurable R h.val)

/-- The actual diagonal descends to the principal quotient by proved invariance. -/
def quotientDiagonal (N : ℕ) (R : ℝ) : PrincipalSurface N → ℝ≥0∞ :=
  Quotient.lift (fun z => overlap N R z z) (by
    intro z w h
    obtain ⟨a,ha⟩ := h
    rw [← ha]
    exact overlap_ambient N R a.val w w)

@[simp] lemma quotientDiagonal_projection (N : ℕ) (R : ℝ) (z : ℍ) :
    quotientDiagonal N R (principalProjection N z) = overlap N R z z := rfl

lemma quotientDiagonal_measurable (N : ℕ) (R : ℝ) : Measurable (quotientDiagonal N R) :=
  measurable_from_quotient.mpr (overlap_diagonal_measurable N R)

/-- This is an integral on the actual quotient with the explicit truncated
bundle measure, rather than an unproved indicator restriction of full area. -/
theorem compactBundle_quotientDiagonal (N : ℕ) [NeZero N] (D R : ℝ) :
    (∫⁻ q, quotientDiagonal N R q ∂compactBundleMeasure N D) =
      compactBundleDiagonal N D R := by
  rw [compactBundle_lintegral N D _ (quotientDiagonal_measurable N R)]
  rfl

/-- Comparison with the canonical measure follows from the original actual
principal-bundle formula, for arbitrary measurable nonnegative test functions. -/
theorem compactBundle_test_le_principal (N : ℕ) [NeZero N] (D : ℝ)
    (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q ∂compactBundleMeasure N D) ≤ ∫⁻ q, F q ∂principalBundleMeasure N := by
  rw [compactBundle_lintegral N D F hF, principalBundle_lintegral N F hF]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro c _
  exact lintegral_mono_set Set.inter_subset_left

/-- The truncation is dominated by the original canonical measure. -/
theorem compactBundleMeasure_le_principal (N : ℕ) [NeZero N] (D : ℝ) :
    compactBundleMeasure N D ≤ principalBundleMeasure N := by
  apply Measure.le_iff.mpr
  intro s hs
  have h := compactBundle_test_le_principal N D (s.indicator (fun _ => 1))
    (measurable_const.indicator hs)
  simpa only [lintegral_indicator hs, lintegral_const, Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, mul_one, one_mul] using h

/-- Central signs give the same lifted cell pointwise; disjointness of all
SL₂ coset sheets is not used or asserted by our truncated integration. -/
theorem central_lift_duplicate (N : ℕ) (g : IntegralGroup) (z : ℍ) :
    principalProjection N ((-g) • z) = principalProjection N (g • z) := by
  rw [ModularGroup.SL_neg_smul]

/-- Identification with the original actual canonical-area convolution square. -/
theorem quotientDiagonal_eq_convolution (N : ℕ) [NeZero N] (R : ℝ)
    (q : PrincipalSurface N) :
    quotientDiagonal N R q =
      ∫⁻ x, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R) q x *
        automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R) q x
        ∂principalBundleMeasure N := by
  induction q using Quotient.inductionOn with | h z =>
    exact (cutoff_overlap_unfold N R z z).symm

/-- Actual quotient integration, with an actual compact base and actual area. -/
theorem actual_compact_quotient_diagonal (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ R : ℝ, 0 ≤ R →
      (∫⁻ q, quotientDiagonal N R q ∂compactBundleMeasure N D) ≤
        (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
          halfPlaneArea (compactBase D) *
          ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ))) := by
  simpa only [compactBundle_quotientDiagonal] using actual_compact_bundle_diagonal D hD ε hε

end
end InitialGap.CompactContinuation20261016
