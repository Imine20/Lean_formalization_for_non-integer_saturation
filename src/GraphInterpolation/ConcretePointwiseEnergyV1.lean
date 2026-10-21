import GraphInterpolation.ConcreteGradientExpansionV1
import GraphInterpolation.ConcreteFiniteGradientEnergyV1

/-!
# Actual gradient sum controlled by the original five-occurrence energy

SOURCE_ONLY_NOT_COMPILED. The alphabet, actual coefficient gradient bound and
integral word length are all derived before ALL levels and data. The actual
right-translated scalar lift has the proved anchored gradient expansion.
This is a pointwise Euclidean-coordinate sum on the actual compact core;
identification with original bundle energy and geometric integration remain
separate. No alphabet, derivative, graph-energy or spectral certificate is
an input. The constant may depend on the fixed cutoff scale Y.
-/
namespace GraphInterpolation.ConcretePointwiseEnergyV1
open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteFiniteAlphabetV1 GraphInterpolation.ConcreteCoefficientDerivativeV1
open GraphInterpolation.ConcreteGradientExpansionV1 GraphInterpolation.ConcreteFiniteGradientEnergyV1
open ConductorTower20261016
open scoped MatrixGroups BigOperators
noncomputable section

/-- The full original finite-group sum has one coefficient chosen BEFORE ALL levels and data. -/
theorem exists_actual_pointwise_energy_constant (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : OriginalGroup n → ℝ) (z : ℍ),
      z ∈ actualCoreSet Y →
      (∑ x : OriginalGroup n,
        Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z)) ≤
        2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
          C * rawEnergy (reducedList (n + 1)) f := by
  classical
  obtain ⟨U, S, D, hU, hKU, hD, hbound, hexp, hpg, hgrad, hsg, hanch⟩ :=
    exists_actual_gradient_expansions Y hY
  obtain ⟨K, hK⟩ := exists_uniform_weightedDifference_word_energy S
  refine ⟨2 * ((4 : ℝ) ^ S.card * D ^ 2 * ((S.card : ℝ) * (4 : ℝ) ^ K)), by positivity, ?_⟩
  intro n f z hz
  have hv : ∀ g ∈ S, Complex.normSq (coefficientGradientY Y g z) ≤ D ^ 2 := by
    intro g hg
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hD).mpr (hbound g hg z hz)
  have ha (x : OriginalGroup n) :
      actualGradientY n Y (fun u => f (u * x)) z =
        (f x : ℂ) * ratioGradientY Y z +
          weightedDifference n S (fun g => coefficientGradientY Y g z) f x := by
    rw [hgrad n (fun u => f (u * x)) z hz, hpg z hz]
    unfold weightedDifference
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    push_cast
    ring
  have hp (x : OriginalGroup n) :
      Complex.normSq (actualGradientY n Y (fun u => f (u * x)) z) ≤
        2 * Complex.normSq (ratioGradientY Y z) * (f x) ^ 2 +
          2 * Complex.normSq (weightedDifference n S (fun g => coefficientGradientY Y g z) f x) := by
    rw [ha]
    have h := normSq_add_le_two ((f x : ℂ) * ratioGradientY Y z)
      (weightedDifference n S (fun g => coefficientGradientY Y g z) f x)
    rw [normSq_real_mul] at h
    simpa only [mul_assoc] using h
  have hw := hK n (fun g => coefficientGradientY Y g z) f (D ^ 2) (sq_nonneg D) hv
  calc
    _ ≤ ∑ x : OriginalGroup n,
        (2 * Complex.normSq (ratioGradientY Y z) * (f x) ^ 2 +
          2 * Complex.normSq (weightedDifference n S (fun g => coefficientGradientY Y g z) f x)) :=
      Finset.sum_le_sum (fun x _ => hp x)
    _ = 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
        2 * ∑ x : OriginalGroup n,
          Complex.normSq (weightedDifference n S (fun g => coefficientGradientY Y g z) f x) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * Complex.normSq (ratioGradientY Y z) * (∑ x, (f x) ^ 2) +
        2 * ((4 : ℝ) ^ S.card * D ^ 2 * ((S.card : ℝ) * (4 : ℝ) ^ K) *
          rawEnergy (reducedList (n + 1)) f) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by ring

end
end GraphInterpolation.ConcretePointwiseEnergyV1
