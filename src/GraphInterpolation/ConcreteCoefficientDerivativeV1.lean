import GraphInterpolation.ConcreteFiniteAlphabetV1
import InitialGap.PrincipalHyperbolicDifferential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact

/-!
# Actual Euclidean coefficient gradients and finite-alphabet compact bounds

SOURCE_NOT_COMPILED. Every gradient below is gradientCoordinates of the REAL
fderiv of the actual coefficient composed with the actual ofComplex coordinate.
No manifold derivative surrogate or supplied derivative bound occurs. For each
fixed Y and finite actual alphabet, compactness proves one bound BEFORE every
congruence level and every graph datum. The final existential alphabet is the
proved compact-neighborhood transporter alphabet, not an input certificate.
No uniform bound in Y, product-energy inequality, or spectral gap is claimed.
-/

namespace GraphInterpolation.ConcreteCoefficientDerivativeV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalHyperbolicDifferential20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteCoefficientsV1 GraphInterpolation.ConcreteFiniteAlphabetV1
open scoped MatrixGroups Manifold ContDiff BigOperators

noncomputable section

/-- The actual scalar coefficient in the original real complex-plane coordinate. -/
def extendedCoefficientY (Y : ℝ) (g : IntegralGroup) (w : ℂ) : ℝ :=
  coefficientY Y g (UpperHalfPlane.ofComplex w)

/-- The actual Euclidean gradient coordinates of its real Frechet derivative. -/
def coefficientGradientY (Y : ℝ) (g : IntegralGroup) (z : ℍ) : ℂ :=
  gradientCoordinates (fderiv ℝ (extendedCoefficientY Y g) (z : ℂ))

/-- Real restriction of the existing complex smooth local inverse coordinate. -/
theorem ofComplex_real_contMDiffAt (z : ℍ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.ofComplex (z : ℂ) := by
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ UpperHalfPlane.ofComplex (z : ℂ) :=
    UpperHalfPlane.contMDiffAt_ofComplex z.im_pos
  have hh := _root_.contMDiffAt_iff.mp hc
  apply _root_.contMDiffAt_iff.mpr
  exact ⟨hh.1, hh.2.restrict_scalars ℝ⟩

theorem extendedCoefficientY_contDiffAt (Y : ℝ) (hY : 4 ≤ Y) (g : IntegralGroup) (z : ℍ) :
    ContDiffAt ℝ ∞ (extendedCoefficientY Y g) (z : ℂ) := by
  change ContDiffAt ℝ ∞ (coefficientY Y g ∘ UpperHalfPlane.ofComplex) (z : ℂ)
  exact (((coefficientY_contMDiff Y hY g) (UpperHalfPlane.ofComplex (z : ℂ))).comp
    (z : ℂ) (ofComplex_real_contMDiffAt z)).contDiffAt

/-- Continuity is proved for the actual real covector, before evaluating its coordinates. -/
theorem coefficient_fderiv_continuous (Y : ℝ) (hY : 4 ≤ Y) (g : IntegralGroup) :
    Continuous (fun z : ℍ => fderiv ℝ (extendedCoefficientY Y g) (z : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ((extendedCoefficientY_contDiffAt Y hY g z).fderiv_right (m := 0) (by simp)).continuousAt.comp
    UpperHalfPlane.continuous_coe.continuousAt

/-- The original two real coordinate evaluations give a continuous complex gradient. -/
theorem coefficientGradientY_continuous (Y : ℝ) (hY : 4 ≤ Y) (g : IntegralGroup) :
    Continuous (coefficientGradientY Y g) := by
  have hd := coefficient_fderiv_continuous Y hY g
  unfold coefficientGradientY gradientCoordinates
  exact (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).add
    ((Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).mul continuous_const)

/-- An actual finite alphabet has a derived uniform compact-core bound, with no input bound. -/
theorem finite_coefficient_gradient_bound (Y : ℝ) (hY : 4 ≤ Y) (S : Finset IntegralGroup) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g ∈ S, ∀ z ∈ actualCoreSet Y, ‖coefficientGradientY Y g z‖ ≤ D := by
  classical
  have hb : ∀ g : IntegralGroup, ∃ C : ℝ,
      ∀ z ∈ actualCoreSet Y, ‖coefficientGradientY Y g z‖ ≤ C := by
    intro g
    obtain ⟨C, hC⟩ := (actualCoreSet_isCompact Y hY).bddAbove_image
      ((coefficientGradientY_continuous Y hY g).norm.continuousOn)
    exact ⟨C, fun z hz => hC (Set.mem_image_of_mem _ hz)⟩
  choose C hC using hb
  refine ⟨∑ g ∈ S, max (C g) 0, Finset.sum_nonneg (fun g _ => le_max_right (C g) 0), ?_⟩
  intro g hg z hz
  exact (hC g z hz).trans ((le_max_left (C g) 0).trans
    (Finset.single_le_sum (fun i _ => le_max_right (C i) 0) hg))

/-- The SAME derived finite expansion alphabet has a bound before ALL levels and graph data. -/
theorem exists_bounded_actual_finite_expansion (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ (U : Set ℍ) (S : Finset IntegralGroup) (D : ℝ),
      IsOpen U ∧ actualCoreSet Y ⊆ U ∧ 0 ≤ D ∧
      (∀ g ∈ S, ∀ z ∈ actualCoreSet Y, ‖coefficientGradientY Y g z‖ ≤ D) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ), z ∈ U →
        cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z =
          ∑ g ∈ S, coefficientY Y g z * f (originalReduction n g)) := by
  obtain ⟨U, S, hU, hKU, hexp⟩ := exists_finite_expansion_near_core Y hY
  obtain ⟨D, hD, hbound⟩ := finite_coefficient_gradient_bound Y hY S
  exact ⟨U, S, D, hU, hKU, hD, hbound, hexp⟩

end
end GraphInterpolation.ConcreteCoefficientDerivativeV1
