import GraphInterpolation.SmoothCandidate
import GraphInterpolation.Periodization

/-!
# Linearity of the actual original congruence candidate

SOURCE_ONLY_NOT_COMPILED. Additivity of the actual infinite-group finsum uses
finite weighted supports derived from the compact seed and the proved actual
transporter bound. No finite-support certificate is an extra hypothesis.
Scalar linearity and division identities retain the total-field convention at
zero denominator. The codomain below is the actual principal-surface function
space, not a supplied Hilbert-space or energy-transfer certificate. No L2
membership, continuity of a linear operator, norm bound, or gap is claimed.
-/

namespace GraphInterpolation.ConcreteLinearityV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups BigOperators

noncomputable section

/-- Arbitrary graph coefficients do not enlarge the actual finite orbit support. -/
theorem weighted_orbit_support_finite (rho : ℍ → ℝ) (hs : HasCompactSupport rho)
    (a : IntegralGroup → ℝ) (z : ℍ) :
    (Function.support (fun g : IntegralGroup => rho (g • z) * a g)).Finite := by
  apply (finite_orbit_support rho hs z).subset
  intro g hg
  exact left_ne_zero_of_mul hg

theorem graphNumerator_zero (n : ℕ) (rho : ℍ → ℝ) (z : ℍ) :
    graphNumerator n rho 0 z = 0 := by
  simp [graphNumerator]

/-- Both finite-support premises of finsum additivity are discharged from the actual compact seed. -/
theorem graphNumerator_add (n : ℕ) (rho : ℍ → ℝ) (hs : HasCompactSupport rho)
    (f h : OriginalGroup n → ℝ) (z : ℍ) :
    graphNumerator n rho (f + h) z = graphNumerator n rho f z + graphNumerator n rho h z := by
  unfold graphNumerator
  simp only [Pi.add_apply, mul_add]
  exact finsum_add_distrib
    (weighted_orbit_support_finite rho hs (fun g => f (originalReduction n g)) z)
    (weighted_orbit_support_finite rho hs (fun g => h (originalReduction n g)) z)

/-- Real scalar multiplication commutes with this exact finsum, including scalar zero. -/
theorem graphNumerator_smul (n : ℕ) (rho : ℍ → ℝ) (c : ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    graphNumerator n rho (c • f) z = c * graphNumerator n rho f z := by
  unfold graphNumerator
  calc
    _ = ∑ᶠ g : IntegralGroup, c * (rho (g • z) * f (originalReduction n g)) := by
      apply finsum_congr
      intro g
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := (mul_finsum (fun g : IntegralGroup => rho (g • z) * f (originalReduction n g)) c).symm

theorem graphLift_zero (n : ℕ) (rho : ℍ → ℝ) (z : ℍ) : graphLift n rho 0 z = 0 := by
  simp only [graphLift, graphNumerator_zero, zero_div]

/-- No nonzero-denominator hypothesis occurs in additivity. -/
theorem graphLift_add (n : ℕ) (rho : ℍ → ℝ) (hs : HasCompactSupport rho)
    (f h : OriginalGroup n → ℝ) (z : ℍ) :
    graphLift n rho (f + h) z = graphLift n rho f z + graphLift n rho h z := by
  simp only [graphLift, graphNumerator_add n rho hs f h z, add_div]

theorem graphLift_smul (n : ℕ) (rho : ℍ → ℝ) (c : ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    graphLift n rho (c • f) z = c * graphLift n rho f z := by
  simp only [graphLift, graphNumerator_smul, div_eq_mul_inv, mul_assoc]

/-- The zero-denominator boundary is the zero value, consistently for every graph datum. -/
theorem graphLift_of_periodize_eq_zero (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) (hz : periodize rho z = 0) :
    graphLift n rho f z = 0 := by
  simp only [graphLift, hz, div_zero]

theorem cutoffGraphLift_zero (n : ℕ) (rho phi : ℍ → ℝ) (z : ℍ) :
    cutoffGraphLift n rho phi 0 z = 0 := by
  simp only [cutoffGraphLift, graphLift_zero, mul_zero]

theorem cutoffGraphLift_add (n : ℕ) (rho phi : ℍ → ℝ) (hs : HasCompactSupport rho)
    (f h : OriginalGroup n → ℝ) (z : ℍ) :
    cutoffGraphLift n rho phi (f + h) z =
      cutoffGraphLift n rho phi f z + cutoffGraphLift n rho phi h z := by
  simp only [cutoffGraphLift, graphLift_add n rho hs f h z, mul_add]

theorem cutoffGraphLift_smul (n : ℕ) (rho phi : ℍ → ℝ) (c : ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    cutoffGraphLift n rho phi (c • f) z = c * cutoffGraphLift n rho phi f z := by
  simp only [cutoffGraphLift, graphLift_smul]
  ring

/-- Descent uses the existing actual quotient lift and the same full-integral-group invariance. -/
theorem cutoffGraphCandidate_zero (n : ℕ) (rho phi : ℍ → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z) :
    cutoffGraphCandidate n rho phi 0 hp = 0 := by
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  change cutoffGraphLift n rho phi 0 z = 0
  exact cutoffGraphLift_zero n rho phi z

theorem cutoffGraphCandidate_add (n : ℕ) (rho phi : ℍ → ℝ) (hs : HasCompactSupport rho)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (f h : OriginalGroup n → ℝ) :
    cutoffGraphCandidate n rho phi (f + h) hp =
      cutoffGraphCandidate n rho phi f hp + cutoffGraphCandidate n rho phi h hp := by
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  change cutoffGraphLift n rho phi (f + h) z =
    cutoffGraphLift n rho phi f z + cutoffGraphLift n rho phi h z
  exact cutoffGraphLift_add n rho phi hs f h z

theorem cutoffGraphCandidate_smul (n : ℕ) (rho phi : ℍ → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (c : ℝ) (f : OriginalGroup n → ℝ) :
    cutoffGraphCandidate n rho phi (c • f) hp = c • cutoffGraphCandidate n rho phi f hp := by
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  change cutoffGraphLift n rho phi (c • f) z = c * cutoffGraphLift n rho phi f z
  exact cutoffGraphLift_smul n rho phi c f z

/-- The constructed linear map is exactly the original cutoffGraphCandidate, not an abstract witness. -/
def cutoffGraphCandidateLinearMap (n : ℕ) (rho phi : ℍ → ℝ) (hs : HasCompactSupport rho)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z) :
    (OriginalGroup n → ℝ) →ₗ[ℝ] (PrincipalSurface (3 ^ (n + 1)) → ℝ) where
  toFun := fun f => cutoffGraphCandidate n rho phi f hp
  map_add' f h := cutoffGraphCandidate_add n rho phi hs hp f h
  map_smul' c f := cutoffGraphCandidate_smul n rho phi hp c f

@[simp] theorem cutoffGraphCandidateLinearMap_apply (n : ℕ) (rho phi : ℍ → ℝ)
    (hs : HasCompactSupport rho) (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (f : OriginalGroup n → ℝ) :
    cutoffGraphCandidateLinearMap n rho phi hs hp f = cutoffGraphCandidate n rho phi f hp := rfl

@[simp] theorem cutoffGraphCandidateLinearMap_projection (n : ℕ) (rho phi : ℍ → ℝ)
    (hs : HasCompactSupport rho) (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    cutoffGraphCandidateLinearMap n rho phi hs hp f (principalProjection (3 ^ (n + 1)) z) =
      cutoffGraphLift n rho phi f z := rfl

end
end GraphInterpolation.ConcreteLinearityV1
