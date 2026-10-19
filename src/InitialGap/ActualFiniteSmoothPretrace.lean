import InitialGap.ActualSignedUnfolding
import InitialGap.ActualMultiplier
import InitialGap.CompactQuotientDiagonal
import InitialGap.PrincipalGradientHilbertForm

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators ContDiff
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016 SphericalMultiplier20261016 CompactContinuation20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016

/-- A genuine smooth ambient representative, with invariance in the original group. -/
structure SmoothInvariant (N : ℕ) where
  ambient : ℝ × ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ ambient upperCoordinateDomain
  invariant : ∀ (g : CongruenceSubgroup.Gamma N) (x : ℍ),
    ambient ((g • x).re, (g • x).im) = ambient (x.re, x.im)

def SmoothInvariant.descent {N : ℕ} (f : SmoothInvariant N) : PrincipalSurface N → ℝ :=
  Quotient.lift (fun x : ℍ => f.ambient (x.re, x.im)) (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    rw [← hg]
    exact f.invariant g y)

@[simp] lemma SmoothInvariant.descent_projection {N : ℕ} (f : SmoothInvariant N) (x : ℍ) :
    f.descent (principalProjection N x) = f.ambient (x.re, x.im) := rfl

lemma SmoothInvariant.continuous_lift {N : ℕ} (f : SmoothInvariant N) :
    Continuous (fun x : ℍ => f.ambient (x.re, x.im)) := by
  apply f.smooth.continuousOn.comp_continuous
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
  intro x
  exact x.im_pos

lemma SmoothInvariant.measurable_descent {N : ℕ} (f : SmoothInvariant N) :
    Measurable f.descent :=
  measurable_from_quotient.mpr f.continuous_lift.measurable

/-- Only natural eigenfamily data are assumed. The regularization/existence bridge
is deliberately a separate task. No coefficient or pretrace identity is a field. -/
structure SmoothEigenfamily (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (ι : Type*) (s : ℝ) where
  vector : ι → HilbertDomain N
  orthonormal : Orthonormal ℝ (fun i => scalarInclusion N (vector i))
  representative : ι → SmoothInvariant N
  agreement : ∀ i, (scalarInclusion N (vector i) : PrincipalSurface N → ℝ)
    =ᵐ[principalBundleMeasure N] (representative i).descent
  equation : ∀ i (x : ℍ), hyperbolicLaplacian (representative i).ambient x =
    s * (1-s) * (representative i).ambient (x.re, x.im)
  energy : ∀ i, energyBilinear N (vector i) (vector i) =
    s * (1-s) * ‖scalarInclusion N (vector i)‖^2

variable {N : ℕ} [NeZero N] [Fact (3 ≤ N)] {ι : Type*} {s R : ℝ}

/-- Quotient integrability is derived from original L2 scalars and actual row L2. -/
lemma SmoothEigenfamily.row_product_integrable (V : SmoothEigenfamily N ι s)
    (hR : 0 ≤ R) (i : ι) (z : ℍ) :
    Integrable (fun q => realRow N R z q * (V.representative i).descent q)
      (principalBundleMeasure N) := by
  apply (L2_row_integrable N hR z (scalarInclusion N (V.vector i))).congr
  filter_upwards [V.agreement i] with q hq
  rw [hq]

/-- The ambient sharp-cutoff integrand is integrable, by true weighted norm unfolding. -/
lemma SmoothEigenfamily.seed_product_integrable (V : SmoothEigenfamily N ι s)
    (hR : 0 ≤ R) (i : ι) (z : ℍ) :
    Integrable (fun x : ℍ => (cutoffSeed R z x).toReal *
      (V.representative i).ambient (x.re, x.im)) halfPlaneArea :=
  cutoff_lift_integrable N hR z _ (V.representative i).measurable_descent
    (V.row_product_integrable hR i z)

/-- Actual coefficient identity, composed from signed unfolding and the proved multiplier. -/
theorem SmoothEigenfamily.coefficient (V : SmoothEigenfamily N ι s)
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) (i : ι) (z : ℍ) :
    (∫ q, scalarInclusion N (V.vector i) q * realRow N R z q
      ∂principalBundleMeasure N) =
      cutoffTransform R s * (V.representative i).ambient (z.re, z.im) := by
  calc
    _ = ∫ q, realRow N R z q * (V.representative i).descent q
        ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [V.agreement i] with q hq
      rw [hq, mul_comm]
    _ = ∫ x : ℍ, (cutoffSeed R z x).toReal *
        (V.representative i).ambient (x.re, x.im) ∂halfPlaneArea :=
      cutoff_weighted_signed_unfold N hR z _ (V.representative i).measurable_descent
        (V.row_product_integrable hR i z) (V.seed_product_integrable hR i z)
    _ = _ := actual_eigenfunction_cutoff_multiplier hs0 hs1 hR
      (V.representative i).smooth (V.equation i) z

/-- The finite pretrace inequality at EVERY actual quotient point. -/
theorem SmoothEigenfamily.pointwise_pretrace (V : SmoothEigenfamily N ι s)
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) (t : Finset ι)
    (q : PrincipalSurface N) :
    ∑ i ∈ t, (cutoffTransform R s)^2 * ((V.representative i).descent q)^2 ≤
      (quotientDiagonal N R q).toReal := by
  induction q using Quotient.inductionOn with | h z =>
    have hb := actual_row_Bessel N hR t (fun i => scalarInclusion N (V.vector i))
      V.orthonormal z
    simp_rw [V.coefficient hs0 hs1 hR, Real.norm_eq_abs, sq_abs, mul_pow] at hb
    exact hb

/-- Canonical AE agreement also holds for the actual compact bundle measure. -/
lemma SmoothEigenfamily.compact_agreement (V : SmoothEigenfamily N ι s) (D : ℝ) (i : ι) :
    (scalarInclusion N (V.vector i) : PrincipalSurface N → ℝ)
      =ᵐ[compactBundleMeasure N D] (V.representative i).descent :=
  (V.agreement i).filter_mono (ae_mono (compactBundleMeasure_le_principal N D))

lemma SmoothEigenfamily.compact_square_integrable (V : SmoothEigenfamily N ι s)
    (D : ℝ) (i : ι) :
    Integrable (fun q => ((V.representative i).descent q)^2) (compactBundleMeasure N D) := by
  have h : Integrable (fun q => (scalarInclusion N (V.vector i) q)^2)
      (principalBundleMeasure N) := by
    simpa only [RCLike.inner_apply, conj_trivial, pow_two] using
      (L2.integrable_inner (𝕜 := ℝ) (scalarInclusion N (V.vector i))
        (scalarInclusion N (V.vector i)))
  apply (h.mono_measure (compactBundleMeasure_le_principal N D)).congr
  filter_upwards [V.compact_agreement D i] with q hq
  rw [hq]

lemma SmoothEigenfamily.scalar_mass_one (V : SmoothEigenfamily N ι s) (i : ι) :
    ‖scalarInclusion N (V.vector i)‖^2 = 1 := by
  rw [V.orthonormal.norm_eq_one i]
  norm_num

lemma SmoothEigenfamily.gradient_energy (V : SmoothEigenfamily N ι s) (i : ι) :
    ‖gradientProjection N (V.vector i)‖^2 = s*(1-s) := by
  have he := V.energy i
  change inner ℝ (gradientProjection N (V.vector i)) (gradientProjection N (V.vector i)) = _ at he
  rw [real_inner_self_eq_norm_sq, V.scalar_mass_one, mul_one] at he
  exact he

end InitialGap.FinitePretrace20261016
