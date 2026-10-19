import GraphInterpolation.ConcreteCoefficientsV1
import GraphInterpolation.ConcreteRatioFDProfileV1
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# One actual finite integral alphabet near the compact modular core

SOURCE_NOT_COMPILED. For every fixed Y>=4, a compact neighborhood and a finite
set of ACTUAL integral matrices are derived. They are selected before every
congruence level and every graph datum. The set is obtained from the proved
finite compact transporter theorem; no neighborhood, alphabet, local-finiteness
or finite-expansion certificate is an input. The ineffective center and every
original reduction occurrence are retained. No uniform bound in Y, word-length
estimate, derivative bound, or graph-to-Dirichlet inequality is claimed here.
-/

namespace GraphInterpolation.ConcreteFiniteAlphabetV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioFDProfileV1 GraphInterpolation.ConcreteCoefficientsV1
open scoped MatrixGroups BigOperators

noncomputable section

/-- The core is literally the actual modular domain intersected with the actual closed cutoff support. -/
def actualCoreSet (Y : ℝ) : Set ℍ := ModularGroup.fd ∩ tsupport (ratioY Y)

theorem actualCoreSet_isCompact (Y : ℝ) (hY : 4 ≤ Y) : IsCompact (actualCoreSet Y) :=
  ratioY_fd_support_isCompact Y hY

/-- A single actual alphabet works on an open neighborhood, before ALL levels and graph data. -/
theorem exists_compact_neighborhood_alphabet (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ (L U : Set ℍ) (S : Finset IntegralGroup),
      IsCompact L ∧ IsOpen U ∧ actualCoreSet Y ⊆ U ∧ U ⊆ L ∧
      (∀ z ∈ U, ∀ g : IntegralGroup, g ∉ S → rhoY (2 * Y) (g • z) = 0) ∧
      (∀ z ∈ U, ∀ g : IntegralGroup, g ∉ S → coefficientY Y g z = 0) ∧
      (∀ z ∈ U, (∑ g ∈ S, coefficientY Y g z) = ratioY Y z) ∧
      (∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ), z ∈ U →
        cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z =
          ∑ g ∈ S, coefficientY Y g z * f (originalReduction n g)) := by
  classical
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between (actualCoreSet_isCompact Y hY)
    isOpen_univ (subset_univ (actualCoreSet Y))
  have h2Y : 4 ≤ 2 * Y := by linarith
  have hf : (transporters L (tsupport (rhoY (2 * Y)))).Finite :=
    transporters_finite L (tsupport (rhoY (2 * Y))) hL (rhoY_hasCompactSupport (2 * Y) h2Y)
  let U : Set ℍ := interior L
  let S : Finset IntegralGroup := hf.toFinset
  have hseed : ∀ z ∈ U, ∀ g : IntegralGroup, g ∉ S → rhoY (2 * Y) (g • z) = 0 := by
    intro z hz g hg
    by_contra hn
    apply hg
    exact hf.mem_toFinset.mpr ⟨z, interior_subset hz, subset_closure hn⟩
  have hcoef : ∀ z ∈ U, ∀ g : IntegralGroup, g ∉ S → coefficientY Y g z = 0 := by
    intro z hz g hg
    simp only [coefficientY, hseed z hz g hg, zero_div, mul_zero]
  refine ⟨L, U, S, hL, isOpen_interior, hKL, interior_subset, hseed, hcoef, ?_, ?_⟩
  · intro z hz
    have hs : Function.support (fun g : IntegralGroup => coefficientY Y g z) ⊆ S := by
      intro g hg
      by_contra hn
      exact hg (hcoef z hz g hn)
    calc
      _ = ∑ᶠ g : IntegralGroup, coefficientY Y g z :=
        (finsum_eq_sum_of_support_subset _ hs).symm
      _ = ratioY Y z := coefficientY_partition Y hY z
  · intro n f z hz
    rw [cutoffGraphLift_coefficientY]
    apply finsum_eq_sum_of_support_subset
    intro g hg
    by_contra hn
    exact (left_ne_zero_of_mul hg) (hcoef z hz g hn)

/-- The neighborhood expansion has no auxiliary compact-set or seed hypothesis. -/
theorem exists_finite_expansion_near_core (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ (U : Set ℍ) (S : Finset IntegralGroup), IsOpen U ∧ actualCoreSet Y ⊆ U ∧
      ∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ), z ∈ U →
        cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z =
          ∑ g ∈ S, coefficientY Y g z * f (originalReduction n g) := by
  obtain ⟨_, U, S, _, hU, hKU, _, _, _, _, hexp⟩ :=
    exists_compact_neighborhood_alphabet Y hY
  exact ⟨U, S, hU, hKU, hexp⟩

end
end GraphInterpolation.ConcreteFiniteAlphabetV1
