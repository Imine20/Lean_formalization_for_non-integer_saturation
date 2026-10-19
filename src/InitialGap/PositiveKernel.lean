import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import InitialGap.PrincipalUnfolding
import InitialGap.QuotientArea
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.PositiveKernel20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section

/-- The hyperbolic point pair parameter, with the conventional factor four. -/
def pointPair (z w : ℍ) : ℝ := dist (z : ℂ) w ^ 2 / (4 * z.im * w.im)

lemma pointPair_eq (z w : ℍ) : pointPair z w = (Real.cosh (dist z w) - 1) / 2 := by
  rw [UpperHalfPlane.cosh_dist]
  unfold pointPair
  ring

lemma integral_dist_invariant (g : IntegralGroup) (z w : ℍ) :
    dist (g • z) (g • w) = dist z w := by
  let g' := Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g
  have he (v : ℍ) : g' • v = g • v := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  rw [← he z, ← he w]
  exact dist_smul g' z w

lemma pointPair_invariant (g : IntegralGroup) (z w : ℍ) :
    pointPair (g • z) (g • w) = pointPair z w := by
  simp only [pointPair_eq, integral_dist_invariant]

lemma pointPair_measurable (z : ℍ) : Measurable (pointPair z) := by
  have he : pointPair z = fun w => (Real.cosh (dist z w) - 1) / 2 := funext (pointPair_eq z)
  rw [he]
  exact ((Real.continuous_cosh.comp (continuous_const.dist continuous_id)).sub
    continuous_const).div_const 2 |>.measurable

/-- All principal elements occur, including identity and parabolics. -/
def periodKernel (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞) (z w : ℍ) : ℝ≥0∞ :=
  ∑' h : CongruenceSubgroup.Gamma N, k z (h • w)

lemma periodKernel_right (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (a : CongruenceSubgroup.Gamma N) (z w : ℍ) :
    periodKernel N k z (a • w) = periodKernel N k z w := by
  unfold periodKernel
  simp_rw [← mul_smul]
  exact (Equiv.mulRight a).tsum_eq (fun h : CongruenceSubgroup.Gamma N => k z (h • w))

lemma periodKernel_left (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (a : CongruenceSubgroup.Gamma N) (z w : ℍ) :
    periodKernel N k (a • z) w = periodKernel N k z w := by
  have he (h : CongruenceSubgroup.Gamma N) :
      k (a • z) (h • w) = k z ((a⁻¹ * h) • w) := by
    rw [← hk a.val z ((a⁻¹ * h) • w)]
    congr 1
    change h • w = a • ((a⁻¹ * h) • w)
    simp only [mul_smul, smul_inv_smul]
  unfold periodKernel
  simp_rw [he]
  exact (Equiv.mulLeft a⁻¹).tsum_eq (fun h : CongruenceSubgroup.Gamma N => k z (h • w))

/-- Descent in both variables to the actual principal orbit quotient. -/
def automorphicKernel (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w) :
    PrincipalSurface N → PrincipalSurface N → ℝ≥0∞ :=
  Quotient.lift₂ (periodKernel N k) (by
    intro z w z' w' hz hw
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := hw
    rw [← ha, ← hb, periodKernel_left N k hk, periodKernel_right])

@[simp] lemma automorphicKernel_projection (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w) (z w : ℍ) :
    automorphicKernel N k hk (principalProjection N z) (principalProjection N w) =
      periodKernel N k z w := rfl

lemma automorphicKernel_section_measurable (N : ℕ) (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (hm : ∀ z, Measurable (k z)) (q : PrincipalSurface N) :
    Measurable (automorphicKernel N k hk q) := by
  induction q using Quotient.inductionOn with | h z =>
    exact measurable_from_quotient.mpr (principalPeriodization_measurable N (k z) (hm z))

/-- Nonnegative kernel unfolding has no convergence or integrability premise. -/
theorem automorphicKernel_unfold (N : ℕ) [NeZero N] (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (hm : ∀ z, Measurable (k z)) (z : ℍ) :
    (∫⁻ q, automorphicKernel N k hk (principalProjection N z) q
      ∂principalBundleMeasure N) = ∫⁻ w, k z w ∂halfPlaneArea := by
  exact principal_unfolding N (k z) (hm z)

/-- Weighted row unfolding for every nonnegative measurable quotient test function. -/
theorem automorphicKernel_weighted_unfold (N : ℕ) [NeZero N]
    (k : ℍ → ℍ → ℝ≥0∞)
    (hk : ∀ (g : IntegralGroup) z w, k (g • z) (g • w) = k z w)
    (hm : ∀ z, Measurable (k z)) (z : ℍ)
    (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, automorphicKernel N k hk (principalProjection N z) q * F q
      ∂principalBundleMeasure N) =
      ∫⁻ w, k z w * F (principalProjection N w) ∂halfPlaneArea := by
  have he : (fun q => automorphicKernel N k hk (principalProjection N z) q * F q) =
      quotientPeriodization N (fun w => k z w * F (principalProjection N w)) := by
    funext q
    induction q using Quotient.inductionOn with | h w =>
      change (∑' h : CongruenceSubgroup.Gamma N, k z (h • w)) *
        F (principalProjection N w) =
        ∑' h : CongruenceSubgroup.Gamma N,
          k z (h • w) * F (principalProjection N (h • w))
      simp_rw [principalProjection_smul]
      exact ENNReal.tsum_mul_right.symm
  rw [he]
  exact principal_unfolding N _ ((hm z).mul (hF.comp (principalProjection_measurable N)))

/-- A concrete radial seed family. Radial compact support can be supplied by r. -/
def radialSeed (r : ℝ → ℝ≥0∞) (z w : ℍ) := r (pointPair z w)

lemma radialSeed_invariant (r : ℝ → ℝ≥0∞) (g : IntegralGroup) (z w : ℍ) :
    radialSeed r (g • z) (g • w) = radialSeed r z w := by
  simp only [radialSeed, pointPair_invariant]

lemma radialSeed_measurable (r : ℝ → ℝ≥0∞) (hr : Measurable r) (z : ℍ) :
    Measurable (radialSeed r z) := hr.comp (pointPair_measurable z)

/-- Finite radial parameter support; no orbit finiteness is asserted here. -/
def cutoffSeed (R : ℝ) : ℍ → ℍ → ℝ≥0∞ :=
  radialSeed (fun t => if t ≤ R then 1 else 0)

lemma cutoffSeed_measurable (R : ℝ) (z : ℍ) : Measurable (cutoffSeed R z) := by
  apply radialSeed_measurable
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

lemma cutoffSeed_invariant (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    cutoffSeed R (g • z) (g • w) = cutoffSeed R z w :=
  radialSeed_invariant _ g z w

lemma cutoffSeed_zero (R : ℝ) (z w : ℍ) (h : R < pointPair z w) :
    cutoffSeed R z w = 0 := by
  simp [cutoffSeed, radialSeed, not_le.mpr h]

/-- Actual quotient feature square, defined using canonical (not probability) area. -/
def squareKernel (N : ℕ) [NeZero N] (F : PrincipalSurface N → PrincipalSurface N → ℝ)
    (q r : PrincipalSurface N) : ℝ :=
  ∫ x, F q x * F r x ∂principalBundleMeasure N

/-- Every finite real quadratic form is the integral of an actual square.
The explicit integrability condition is on feature products, not on positivity. -/
theorem squareKernel_positive (N : ℕ) [NeZero N] {ι : Type*} (s : Finset ι)
    (F : PrincipalSurface N → PrincipalSurface N → ℝ)
    (q : ι → PrincipalSurface N) (c : ι → ℝ)
    (hi : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => F (q i) x * F (q j) x) (principalBundleMeasure N)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * squareKernel N F (q i) (q j) := by
  have he : (∑ i ∈ s, ∑ j ∈ s, c i * c j * squareKernel N F (q i) (q j)) =
      ∫ x, (∑ i ∈ s, c i * F (q i) x)^2 ∂principalBundleMeasure N := by
    have hterm (i : ι) (hi' : i ∈ s) (j : ι) (hj : j ∈ s) :
        Integrable (fun x => c i * c j * (F (q i) x * F (q j) x))
          (principalBundleMeasure N) := (hi i hi' j hj).const_mul _
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, ∫ x, c i * c j * (F (q i) x * F (q j) x)
          ∂principalBundleMeasure N := by simp only [squareKernel, integral_const_mul]
      _ = ∫ x, ∑ i ∈ s, ∑ j ∈ s, c i * c j * (F (q i) x * F (q j) x)
          ∂principalBundleMeasure N := by
        rw [integral_finset_sum _ (fun i hi' =>
          integrable_finset_sum _ (fun j hj => hterm i hi' j hj))]
        apply Finset.sum_congr rfl
        intro i hi'
        exact (integral_finset_sum _ (fun j hj => hterm i hi' j hj)).symm
      _ = _ := by
        congr 1
        funext x
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi'
        apply Finset.sum_congr rfl
        intro j hj
        ring
  rw [he]
  exact integral_nonneg (fun x => sq_nonneg _)

/-- Gram positivity for genuine canonical-area L² features: product integrability
is now a theorem rather than a hypothesis. -/
theorem L2_squareKernel_positive (N : ℕ) [NeZero N] {ι : Type*} (s : Finset ι)
    (F : PrincipalSurface N → Lp ℝ 2 (principalBundleMeasure N))
    (q : ι → PrincipalSurface N) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
      squareKernel N (fun q x => F q x) (q i) (q j) := by
  apply squareKernel_positive
  intro i hi j hj
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    (L2.integrable_inner (𝕜 := ℝ) (F (q i)) (F (q j)))

/-- Finite Bessel on the actual quotient L² space, with every coefficient an
actual canonical-area integral. This is not yet an automorphic pretrace estimate. -/
theorem quotient_L2_finite_Bessel (N : ℕ) [NeZero N] {ι : Type*} (s : Finset ι)
    (v : ι → Lp ℝ 2 (principalBundleMeasure N)) (hv : Orthonormal ℝ v)
    (f : Lp ℝ 2 (principalBundleMeasure N)) :
    ∑ i ∈ s, ‖∫ x, v i x * f x ∂principalBundleMeasure N‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hb := hv.sum_inner_products_le (s := s) f
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hb

end
end InitialGap.PositiveKernel20261016
