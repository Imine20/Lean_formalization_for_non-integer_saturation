import GraphInterpolation.CongruenceCandidate
import IntegralFiveGeneration20261016.ActualIntegralWords

/-!
# Finite coefficient-gradient algebra for the original five occurrences

SOURCE_ONLY_NOT_COMPILED. The vector coefficients below are arbitrary complex
Euclidean gradient coordinates. This purely finite estimate is to be applied
to the constructed actual smooth coefficients. The coefficient bound remains
an explicit intermediate scalar inequality; deriving it on the actual compact
patch and identifying the actual geometric gradient are separate obligations.
The final integral transporter word length is chosen before all congruence
levels, vectors, graph functions and bounds. No spectral gap is assumed.
-/
namespace GraphInterpolation.ConcreteFiniteGradientEnergyV1
open InitialGap.AnalyticDensity20261016
open ConductorTower20261016 IntegralFiveGeneration20261016
open scoped MatrixGroups BigOperators
noncomputable section

/-- The ordinary two-coordinate inequality, proved by squares of differences. -/
theorem normSq_add_le_two (u v : ℂ) :
    Complex.normSq (u + v) ≤ 2 * Complex.normSq u + 2 * Complex.normSq v := by
  change (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) ≤
    2 * (u.re * u.re + u.im * u.im) + 2 * (v.re * v.re + v.im * v.im)
  nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]

theorem normSq_real_mul (a : ℝ) (u : ℂ) :
    Complex.normSq ((a : ℂ) * u) = Complex.normSq u * a ^ 2 := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  ring

/-- A coarse finite sum bound suffices; no optimized Cauchy constant is needed. -/
theorem normSq_sum_weighted {ι : Type*} (S : Finset ι) (a : ι → ℝ) (v : ι → ℂ) :
    Complex.normSq (∑ g ∈ S, (a g : ℂ) * v g) ≤
      (4 : ℝ) ^ S.card * ∑ g ∈ S, Complex.normSq (v g) * (a g) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hv : 0 ≤ Complex.normSq (v i) * (a i) ^ 2 :=
      mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
    have hs : 0 ≤ ∑ g ∈ S, Complex.normSq (v g) * (a g) ^ 2 :=
      Finset.sum_nonneg (fun g _ => mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
    have hp : 1 ≤ (4 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 2 * Complex.normSq ((a i : ℂ) * v i) +
          2 * Complex.normSq (∑ g ∈ S, (a g : ℂ) * v g) := normSq_add_le_two _ _
      _ ≤ 2 * (Complex.normSq (v i) * (a i) ^ 2) +
          2 * ((4 : ℝ) ^ S.card * ∑ g ∈ S, Complex.normSq (v g) * (a g) ^ 2) := by
        rw [normSq_real_mul]
        nlinarith [ih]
      _ ≤ _ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) hv,
          mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) S.card) hs]

/-- The exact original finite-group differences, retaining left multiplication and every occurrence. -/
def weightedDifference (n : ℕ) (S : Finset IntegralGroup)
    (v : IntegralGroup → ℂ) (f : OriginalGroup n → ℝ) (x : OriginalGroup n) : ℂ :=
  ∑ g ∈ S, ((f (originalReduction n g * x) - f x : ℝ) : ℂ) * v g

theorem weightedDifference_energy (n : ℕ) (S : Finset IntegralGroup)
    (v : IntegralGroup → ℂ) (f : OriginalGroup n → ℝ) :
    (∑ x, Complex.normSq (weightedDifference n S v f x)) ≤
      (4 : ℝ) ^ S.card *
        ∑ g ∈ S, Complex.normSq (v g) * displacement (originalReduction n g) f := by
  classical
  calc
    _ ≤ ∑ x : OriginalGroup n, (4 : ℝ) ^ S.card *
        ∑ g ∈ S, Complex.normSq (v g) * (f (originalReduction n g * x) - f x) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      exact normSq_sum_weighted S (fun g => f (originalReduction n g * x) - f x) v
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum]
      rfl

/-- A compact-patch coefficient bound can now be used without changing any finite-group measure. -/
theorem weightedDifference_energy_of_bound (n : ℕ) (S : Finset IntegralGroup)
    (v : IntegralGroup → ℂ) (f : OriginalGroup n → ℝ) (M : ℝ)
    (hv : ∀ g ∈ S, Complex.normSq (v g) ≤ M) :
    (∑ x, Complex.normSq (weightedDifference n S v f x)) ≤
      (4 : ℝ) ^ S.card * M * ∑ g ∈ S, displacement (originalReduction n g) f := by
  calc
    _ ≤ (4 : ℝ) ^ S.card *
        ∑ g ∈ S, Complex.normSq (v g) * displacement (originalReduction n g) f :=
      weightedDifference_energy n S v f
    _ ≤ (4 : ℝ) ^ S.card *
        ∑ g ∈ S, M * displacement (originalReduction n g) f := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      exact Finset.sum_le_sum (fun g hg =>
        mul_le_mul_of_nonneg_right (hv g hg) (displacement_nonneg _ _))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- One actual integral word bound works before all levels, functions and coefficient vectors. -/
theorem exists_uniform_weightedDifference_word_energy (S : Finset IntegralGroup) :
    ∃ K : ℕ, ∀ (n : ℕ) (v : IntegralGroup → ℂ) (f : OriginalGroup n → ℝ)
      (M : ℝ), 0 ≤ M → (∀ g ∈ S, Complex.normSq (v g) ≤ M) →
      (∑ x, Complex.normSq (weightedDifference n S v f x)) ≤
        (4 : ℝ) ^ S.card * M * ((S.card : ℝ) * (4 : ℝ) ^ K) *
          rawEnergy (reducedList (n + 1)) f := by
  obtain ⟨K, hK⟩ := finite_transporter_raw_energy S
  refine ⟨K, ?_⟩
  intro n v f M hM hv
  have hw := mul_le_mul_of_nonneg_left (hK (n + 1) f)
    (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) S.card) hM)
  have he := weightedDifference_energy_of_bound n S v f M hv
  apply he.trans
  simpa only [originalReduction, quotientMap, mul_assoc] using hw

end
end GraphInterpolation.ConcreteFiniteGradientEnergyV1
