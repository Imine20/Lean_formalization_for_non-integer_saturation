import GraphInterpolation.CongruenceCandidate
import GraphInterpolation.ConcreteRectangleV2

/-!
# Exact reproduction by the original normalized congruence candidate

SOURCE_NOT_COMPILED: complete proof-source preparation only, not elaboration or
native acceptance. Assumptions on rho are explicit INTERMEDIATE conditions and
do not assert that an actual smooth compact bump has yet been instantiated.
The full original integral group, original modulus, actual bundleMap, and actual
finsum numerator/denominator are retained. No norm/energy or gap premise is used.
-/

namespace GraphInterpolation.ConcreteReproductionV3

open UpperHalfPlane InitialGap.AnalyticDensity20261016 ConcreteRectangleV2
open scoped MatrixGroups

noncomputable section

/-- The two actual integral central matrices are distinct. -/
theorem integral_one_ne_neg_one : (1 : IntegralGroup) ≠ -1 := by
  intro h
  have h00 := congrArg (fun A : IntegralGroup => A 0 0) h
  norm_num at h00

/-- The actual entrywise original reduction preserves the negative central matrix. -/
theorem originalReduction_neg_one (n : ℕ) :
    originalReduction n (-1) = -(1 : OriginalGroup n) := by
  ext i j
  simp [originalReduction]

/-- Actual entrywise reduction preserves the negative of every integral matrix. -/
theorem originalReduction_neg (n : ℕ) (A : IntegralGroup) :
    originalReduction n (-A) = -originalReduction n A := by
  ext i j
  simp [originalReduction]

/-- The proved rectangle geometry reduces this ACTUAL full-group finsum to ±I. -/
theorem central_orbit_finsum (rho : ℍ → ℝ) (z : ℍ)
    (hz : z ∈ lowerRectangle) (hs : Function.support rho ⊆ seedStrip)
    (F : IntegralGroup → ℝ) :
    (∑ᶠ g : IntegralGroup, rho (g • z) * F g) =
      rho z * F 1 + rho z * F (-1) := by
  classical
  have hsupport : Function.support (fun g : IntegralGroup => rho (g • z) * F g) ⊆
      (↑({1, -1} : Finset IntegralGroup) : Set IntegralGroup) := by
    intro g hg
    change rho (g • z) * F g ≠ 0 at hg
    have hgr : rho (g • z) ≠ 0 := left_ne_zero_of_mul hg
    have hcentral := fixed_rectangle_transporter_is_central g z hz (hs hgr)
    rcases hcentral with rfl | rfl <;> simp
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  have hneg : (-1 : IntegralGroup) • z = z := by
    simpa only [one_smul] using ModularGroup.SL_neg_smul (1 : IntegralGroup) z
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using integral_one_ne_neg_one),
    Finset.sum_singleton, one_smul, hneg]

/-- The actual denominator is2, not1, for a seed taking value1 on the lower patch. -/
theorem periodize_on_lowerRectangle (rho : ℍ → ℝ) (z : ℍ)
    (hz : z ∈ lowerRectangle) (hr : rho z = 1)
    (hs : Function.support rho ⊆ seedStrip) : periodize rho z = 2 := by
  calc
    periodize rho z = rho z + rho z := by
      simpa only [periodize, mul_one] using
        central_orbit_finsum rho z hz hs (fun _ => (1 : ℝ))
    _ = 2 := by rw [hr]; norm_num

/-- On each ACTUAL inverse bundle sheet, the numerator is twice the even coefficient. -/
theorem graphNumerator_inverse_sheet_on_lowerRectangle (n : ℕ)
    (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (heven : ∀ x : OriginalGroup n, f (-x) = f x)
    (A : IntegralGroup) (z : ℍ) (hz : z ∈ lowerRectangle) (hr : rho z = 1)
    (hs : Function.support rho ⊆ seedStrip) :
    graphNumerator n rho f (A⁻¹ • z) = 2 * f (originalReduction n A) := by
  have hraw : graphNumerator n rho f (A⁻¹ • z) =
      ∑ᶠ k : IntegralGroup, rho (k • z) * f (originalReduction n (k * A)) := by
    unfold graphNumerator
    calc
      _ = ∑ᶠ g : IntegralGroup,
          rho ((g * A⁻¹) • z) * f (originalReduction n ((g * A⁻¹) * A)) := by
        apply finsum_congr
        intro g
        simp [mul_smul, mul_assoc]
      _ = _ := finsum_comp_equiv
        (f := fun k : IntegralGroup => rho (k • z) * f (originalReduction n (k * A)))
        (Equiv.mulRight A⁻¹)
  rw [hraw, central_orbit_finsum rho z hz hs
    (fun k : IntegralGroup => f (originalReduction n (k * A)))]
  simp only [hr, one_mul, neg_mul, originalReduction_neg, heven]
  ring

/-- The factor2 from the center cancels against the actual periodization denominator. -/
theorem graphLift_inverse_sheet_reproduction (n : ℕ)
    (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (heven : ∀ x : OriginalGroup n, f (-x) = f x)
    (A : IntegralGroup) (z : ℍ) (hz : z ∈ lowerRectangle) (hr : rho z = 1)
    (hs : Function.support rho ⊆ seedStrip) :
    graphLift n rho f (A⁻¹ • z) = f (originalReduction n A) := by
  rw [graphLift, graphNumerator_inverse_sheet_on_lowerRectangle n rho f heven A z hz hr hs,
    periodize_invariant rho A⁻¹ z, periodize_on_lowerRectangle rho z hz hr hs]
  ring

/-- In particular the normalized lift reproduces the identity coefficient on the fixed patch. -/
theorem graphLift_on_lowerRectangle (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (heven : ∀ x : OriginalGroup n, f (-x) = f x)
    (z : ℍ) (hz : z ∈ lowerRectangle) (hr : rho z = 1)
    (hs : Function.support rho ⊆ seedStrip) : graphLift n rho f z = f 1 := by
  simpa only [inv_one, one_smul, map_one] using
    graphLift_inverse_sheet_reproduction n rho f heven (1 : IntegralGroup) z hz hr hs

/-- Exact scalar reproduction on the ORIGINAL principal quotient and original bundleMap. -/
theorem graphCandidate_bundleMap_reproduction (n : ℕ)
    (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (heven : ∀ x : OriginalGroup n, f (-x) = f x)
    (A : IntegralGroup) (z : ℍ) (hz : z ∈ lowerRectangle) (hr : rho z = 1)
    (hs : Function.support rho ⊆ seedStrip) :
    graphCandidate n rho f (bundleMap (3 ^ (n + 1)) A z) =
      f (originalReduction n A) := by
  change graphCandidate n rho f
    (principalProjection (3 ^ (n + 1)) (A⁻¹ • z)) = _
  rw [graphCandidate_projection]
  exact graphLift_inverse_sheet_reproduction n rho f heven A z hz hr hs

end
end GraphInterpolation.ConcreteReproductionV3
