import InitialGap.ActualGram

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016

/-- Positive and negative weights are unfolded by the existing unrestricted theorem. -/
theorem cutoff_weighted_ofReal_unfold (N : ℕ) [NeZero N] {R : ℝ}
    (hR : 0 ≤ R) (z : ℍ) (F : PrincipalSurface N → ℝ) (hF : Measurable F) :
    (∫⁻ q, ENNReal.ofReal (realRow N R z q * F q) ∂principalBundleMeasure N) =
      ∫⁻ x, ENNReal.ofReal ((cutoffSeed R z x).toReal *
        F (principalProjection N x)) ∂halfPlaneArea := by
  have hseed (x : ℍ) : ENNReal.ofReal (cutoffSeed R z x).toReal = cutoffSeed R z x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (cutoffSeed_le_one R z x))
  simp_rw [ENNReal.ofReal_mul (realRow_bounds N hR z _).1,
    ofReal_realRow N hR, ENNReal.ofReal_mul ENNReal.toReal_nonneg, hseed]
  exact automorphicKernel_weighted_unfold N _ _ (cutoffSeed_measurable R) z
    (fun q => ENNReal.ofReal (F q)) hF.ennreal_ofReal

/-- Actual signed real unfolding; both Bochner integrals have genuine integrability. -/
theorem cutoff_weighted_signed_unfold (N : ℕ) [NeZero N] {R : ℝ}
    (hR : 0 ≤ R) (z : ℍ) (F : PrincipalSurface N → ℝ) (hF : Measurable F)
    (hleft : Integrable (fun q => realRow N R z q * F q) (principalBundleMeasure N))
    (hright : Integrable (fun x => (cutoffSeed R z x).toReal *
      F (principalProjection N x)) halfPlaneArea) :
    (∫ q, realRow N R z q * F q ∂principalBundleMeasure N) =
      ∫ x, (cutoffSeed R z x).toReal * F (principalProjection N x) ∂halfPlaneArea := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hleft,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hright,
    cutoff_weighted_ofReal_unfold N hR z F hF]
  have hn := cutoff_weighted_ofReal_unfold N hR z (fun q => -F q) hF.neg
  simp only [mul_neg] at hn
  rw [hn]

/-- Norm unfolding transfers integrability from the actual quotient row. -/
theorem cutoff_lift_integrable (N : ℕ) [NeZero N] {R : ℝ}
    (hR : 0 ≤ R) (z : ℍ) (F : PrincipalSurface N → ℝ) (hF : Measurable F)
    (hleft : Integrable (fun q => realRow N R z q * F q) (principalBundleMeasure N)) :
    Integrable (fun x => (cutoffSeed R z x).toReal * F (principalProjection N x))
      halfPlaneArea := by
  refine ⟨((cutoffSeed_measurable R z).ennreal_toReal.mul
    (hF.comp (principalProjection_measurable N))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm := (hasFiniteIntegral_iff_norm _).mp hleft.2
  have hn := cutoff_weighted_ofReal_unfold N hR z (fun q => ‖F q‖) hF.norm
  simpa only [norm_mul, Real.norm_of_nonneg (realRow_bounds N hR z _).1,
    Real.norm_of_nonneg ENNReal.toReal_nonneg] using
    (show (∫⁻ x, ENNReal.ofReal ((cutoffSeed R z x).toReal *
      ‖F (principalProjection N x)‖) ∂halfPlaneArea) < ⊤ from
      hn ▸ (by simpa only [norm_mul,
        Real.norm_of_nonneg (realRow_bounds N hR z _).1] using hnorm))

/-- Every original L2 scalar has integrable products with the actual row. -/
theorem L2_row_integrable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R)
    (z : ℍ) (v : Lp ℝ 2 (principalBundleMeasure N)) :
    Integrable (fun q => realRow N R z q * v q) (principalBundleMeasure N) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (rowL2 N hR z) v
  simp only [RCLike.inner_apply, conj_trivial] at h
  apply h.congr
  filter_upwards [rowL2_ae N hR z] with q hq
  simp only [hq, mul_comm]

end InitialGap.FinitePretrace20261016
