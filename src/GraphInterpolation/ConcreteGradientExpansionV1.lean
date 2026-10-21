import GraphInterpolation.ConcreteCoefficientDerivativeV1
import GraphInterpolation.ConcreteHGMembershipV1
import GraphInterpolation.ConcreteEquivarianceV1
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Actual real-coordinate gradient expansions on the compact modular core

SOURCE_NOT_COMPILED. The full finite alphabet, open neighborhood and derivative
bound are derived before every level, datum and actual bundle sheet. Equalities
are differentiated on a genuine OPEN neighborhood in the actual REAL complex
coordinate, not merely from pointwise equality on the closed modular domain.
The bundle sheet uses the original inverse action and the proved RIGHT shift
f(x*red(A)). No derivative, gradient, partition or deck certificate is a final
input. No integrated product-energy inequality or spectral gap is claimed.
-/

namespace GraphInterpolation.ConcreteGradientExpansionV1

open Set UpperHalfPlane Filter Topology InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalHyperbolicDifferential20261016 InitialGap.PrincipalInvariantEnergy20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteCoefficientsV1 GraphInterpolation.ConcreteFiniteAlphabetV1
open GraphInterpolation.ConcreteCoefficientDerivativeV1 GraphInterpolation.ConcreteHGMembershipV1
open GraphInterpolation.ConcreteEquivarianceV1
open scoped MatrixGroups ContDiff BigOperators

noncomputable section

theorem coordinates_add (L M : ℂ →L[ℝ] ℝ) :
    gradientCoordinates (L + M) = gradientCoordinates L + gradientCoordinates M := by
  simp [gradientCoordinates, add_mul, add_assoc, add_left_comm, add_comm]

theorem coordinates_real_smul (c : ℝ) (L : ℂ →L[ℝ] ℝ) :
    gradientCoordinates (c • L) = (c : ℂ) * gradientCoordinates L := by
  simp only [gradientCoordinates, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_add, mul_assoc]

theorem coordinates_sum (S : Finset IntegralGroup) (L : IntegralGroup → ℂ →L[ℝ] ℝ) :
    gradientCoordinates (∑ g ∈ S, L g) = ∑ g ∈ S, gradientCoordinates (L g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gradientCoordinates]
  | @insert g S hg ih => simp only [Finset.sum_insert hg, coordinates_add, ih]

/-- The actual original scalar lift, differentiated in its REAL complex coordinate. -/
def actualGradientY (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ) (z : ℍ) : ℂ :=
  gradientCoordinates (fderiv ℝ (scalarLift (3 ^ (n + 1)) (actualCandidate n Y f)) (z : ℂ))

def ratioGradientY (Y : ℝ) (z : ℍ) : ℂ :=
  gradientCoordinates (fderiv ℝ (fun w : ℂ => ratioY Y (UpperHalfPlane.ofComplex w)) (z : ℂ))

/-- The actual quotient function pulled back through the original inverse bundle map. -/
def extendedSheetY (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (w : ℂ) : ℝ :=
  actualCandidate n Y f (bundleMap (3 ^ (n + 1)) A (UpperHalfPlane.ofComplex w))

def sheetGradientY (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ) : ℂ :=
  gradientCoordinates (fderiv ℝ (extendedSheetY n Y f A) (z : ℂ))

/-- A proved local calculus lemma; its neighborhood premises are derived in the final theorem. -/
theorem gradient_of_open_expansion (Y : ℝ) (hY : 4 ≤ Y) (S : Finset IntegralGroup)
    (U : Set ℍ) (hU : IsOpen U) (z : ℍ) (hz : z ∈ U)
    (b : ℍ → ℝ) (a : IntegralGroup → ℝ)
    (hexp : ∀ w ∈ U, b w = ∑ g ∈ S, coefficientY Y g w * a g) :
    gradientCoordinates (fderiv ℝ (fun w : ℂ => b (UpperHalfPlane.ofComplex w)) (z : ℂ)) =
      ∑ g ∈ S, (a g : ℂ) * coefficientGradientY Y g z := by
  classical
  have he : b =ᶠ[𝓝 z] (fun w => ∑ g ∈ S, coefficientY Y g w * a g) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hexp w hw
  have ht : Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using
      (ConcreteCoefficientDerivativeV1.ofComplex_real_contMDiffAt z).continuousAt.tendsto
  have hec := he.comp_tendsto ht
  have hfd : fderiv ℝ (fun w : ℂ => b (UpperHalfPlane.ofComplex w)) (z : ℂ) =
      fderiv ℝ (fun w : ℂ => ∑ g ∈ S, extendedCoefficientY Y g w * a g) (z : ℂ) :=
    hec.fderiv_eq
  have hd (g : IntegralGroup) : DifferentiableAt ℝ (extendedCoefficientY Y g) (z : ℂ) :=
    (extendedCoefficientY_contDiffAt Y hY g z).differentiableAt (by simp)
  rw [hfd, fderiv_fun_sum (fun g _ => (hd g).mul_const (a g)), coordinates_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [fderiv_mul_const (hd g) (a g), coordinates_real_smul, coefficientGradientY]

/-- The full original bundle map is EXACTLY the right-translated datum in the original scalar lift. -/
theorem extendedSheetY_eq_right_translate (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ)
    (A : IntegralGroup) :
    extendedSheetY n Y f A =
      scalarLift (3 ^ (n + 1)) (actualCandidate n Y (fun x => f (x * originalReduction n A))) := by
  funext w
  exact cutoffGraphCandidate_bundleMap_right_translate n (rhoY (2 * Y)) (ratioY Y) f
    (ratioY_invariant Y) A (UpperHalfPlane.ofComplex w)

theorem sheetGradientY_eq_right_translate (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ)
    (A : IntegralGroup) (z : ℍ) :
    sheetGradientY n Y f A z = actualGradientY n Y (fun x => f (x * originalReduction n A)) z :=
  congrArg (fun H : ℂ → ℝ => gradientCoordinates (fderiv ℝ H (z : ℂ)))
    (extendedSheetY_eq_right_translate n Y f A)

/-- All actual gradient formulas and bounds use one derived alphabet, before ALL n,f,A. -/
theorem exists_actual_gradient_expansions (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ (U : Set ℍ) (S : Finset IntegralGroup) (D : ℝ),
      IsOpen U ∧ actualCoreSet Y ⊆ U ∧ 0 ≤ D ∧
      (∀ g ∈ S, ∀ z ∈ actualCoreSet Y, ‖coefficientGradientY Y g z‖ ≤ D) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ), z ∈ U →
        cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z =
          ∑ g ∈ S, coefficientY Y g z * f (originalReduction n g)) ∧
      (∀ z ∈ actualCoreSet Y, ratioGradientY Y z = ∑ g ∈ S, coefficientGradientY Y g z) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ), z ∈ actualCoreSet Y →
        actualGradientY n Y f z = ∑ g ∈ S, (f (originalReduction n g) : ℂ) * coefficientGradientY Y g z) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ), z ∈ actualCoreSet Y →
        sheetGradientY n Y f A z =
          ∑ g ∈ S, (f (originalReduction n g * originalReduction n A) : ℂ) * coefficientGradientY Y g z) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ), z ∈ actualCoreSet Y →
        sheetGradientY n Y f A z = (f (originalReduction n A) : ℂ) * ratioGradientY Y z +
          ∑ g ∈ S, ((f (originalReduction n g * originalReduction n A) - f (originalReduction n A) : ℝ) : ℂ) *
            coefficientGradientY Y g z) := by
  classical
  obtain ⟨_, U, S, _, hU, hKU, _, _, _, hpart, hexp⟩ := exists_compact_neighborhood_alphabet Y hY
  obtain ⟨D, hD, hbound⟩ := finite_coefficient_gradient_bound Y hY S
  have hgrad (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ) (hz : z ∈ actualCoreSet Y) :
      actualGradientY n Y f z = ∑ g ∈ S, (f (originalReduction n g) : ℂ) * coefficientGradientY Y g z := by
    have h := gradient_of_open_expansion Y hY S U hU z (hKU hz)
      (cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f) (fun g => f (originalReduction n g))
      (hexp n f)
    change gradientCoordinates (fderiv ℝ (fun w : ℂ =>
      cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f (UpperHalfPlane.ofComplex w)) (z : ℂ)) = _
    exact h
  have hpg (z : ℍ) (hz : z ∈ actualCoreSet Y) :
      ratioGradientY Y z = ∑ g ∈ S, coefficientGradientY Y g z := by
    have h := gradient_of_open_expansion Y hY S U hU z (hKU hz) (ratioY Y) (fun _ => 1) (by
      intro w hw
      simpa only [mul_one] using (hpart w hw).symm)
    simpa only [ratioGradientY, Complex.ofReal_one, one_mul] using h
  have hsg (n : ℕ) (f : OriginalGroup n → ℝ) (A : IntegralGroup) (z : ℍ)
      (hz : z ∈ actualCoreSet Y) : sheetGradientY n Y f A z =
      ∑ g ∈ S, (f (originalReduction n g * originalReduction n A) : ℂ) * coefficientGradientY Y g z :=
    (sheetGradientY_eq_right_translate n Y f A z).trans
      (hgrad n (fun x => f (x * originalReduction n A)) z hz)
  refine ⟨U, S, D, hU, hKU, hD, hbound, hexp, hpg, hgrad, hsg, ?_⟩
  intro n f A z hz
  rw [hsg n f A z hz, hpg z hz, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  push_cast
  ring

end
end GraphInterpolation.ConcreteGradientExpansionV1
