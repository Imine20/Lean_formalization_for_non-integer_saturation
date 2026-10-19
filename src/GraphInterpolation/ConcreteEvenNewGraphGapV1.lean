import GraphInterpolation.ConcreteLastKernelAverageV1
import GraphInterpolation.ConcreteActualNormLowerV1
import GraphInterpolation.ConcreteTransferEnergyV1

/-!
# Eventual central-even graph gap for the actual last congruence-image average

SOURCE_NOT_COMPILED. The only graph constraints are central evenness and zero
of the ACTUAL normalized datum average over the actual congruenceImage subgroup.
Its image under the constructed map has zero original Hilbert congruence average
by the proved intertwining identity. The actual high-level1/16 Dirichlet theorem,
actual scalar norm lower1/48 and actual integrated energy bound are then combined.
This leaf does not identify the quotient subgroup with a matrix reduction kernel,
and does not assert an all-level ambient gap or a full construction theorem.
-/

namespace GraphInterpolation.ConcreteEvenNewGraphGapV1
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalCongruenceWeakEigen20261016
open InitialGap.Continuation005
open GraphInterpolation.ConcreteHGMembershipV1
open GraphInterpolation.ConcreteActualNormLowerV1
open GraphInterpolation.ConcreteTransferEnergyV1
open GraphInterpolation.ConcreteFiniteAverageV1
open GraphInterpolation.ConcreteLastKernelAverageV1
open ConductorTower20261016
open scoped MatrixGroups BigOperators
noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- A single scale, chosen from the already uniform radial constant. -/
def absorptionScale (D : ℝ) : ℝ := max 4 (1536 * D)

/-- Positive padding is independent of levels and data. -/
def paddedGraphGap (C : ℝ) : ℝ := 1 / (1536 * (C + 1))

theorem absorptionScale_ge_four (D : ℝ) : 4 ≤ absorptionScale D := le_max_left _ _

theorem absorptionScale_error (D : ℝ) (hD : 0 ≤ D) :
    0 ≤ D / absorptionScale D ∧ D / absorptionScale D ≤ (1 / 1536 : ℝ) := by
  have hy : 0 < absorptionScale D := lt_of_lt_of_le (by norm_num) (absorptionScale_ge_four D)
  refine ⟨div_nonneg hD hy.le, (div_le_iff₀ hy).mpr ?_⟩
  have hh : 1536 * D ≤ absorptionScale D := le_max_right _ _
  linarith

theorem paddedGraphGap_pos (C : ℝ) (hC : 0 ≤ C) : 0 < paddedGraphGap C :=
  div_pos (by norm_num) (mul_pos (by norm_num) (by linarith))

/-- Pure scalar absorption; the two intermediate bounds are instantiated below. -/
theorem absorb_radial_error (D C M E H : ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hlower : (1 / 768 : ℝ) * M ≤ H)
    (hupper : H ≤ C * E + (D / absorptionScale D) * M) :
    paddedGraphGap C * M ≤ E := by
  have heps : (D / absorptionScale D) * M ≤ (1 / 1536 : ℝ) * M :=
    mul_le_mul_of_nonneg_right (absorptionScale_error D hD).2 hM
  have hstep : (1 / 1536 : ℝ) * M ≤ C * E := by linarith
  have hden : 0 < 1536 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have hm : M ≤ E * (1536 * (C + 1)) := by nlinarith [hstep]
  calc
    _ = M / (1536 * (C + 1)) := by unfold paddedGraphGap; ring
    _ ≤ E := (div_le_iff₀ hden).mpr hm

/-- No coercivity, norm, energy or average-intertwining certificate remains an input. -/
theorem exists_uniform_high_even_congruenceImage_graph_gap :
    ∃ (n0 : ℕ), 2 ≤ n0 ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ), n0 ≤ n + 1 → ∀ f : OriginalGroup n → ℝ,
        (∀ x, f (-x) = f x) →
        quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) (3 ^ n)) f = 0 →
        κ * (∑ x : OriginalGroup n, (f x) ^ 2) ≤ rawEnergy (reducedList (n + 1)) f := by
  classical
  obtain ⟨n0, h0, hgap⟩ := exists_uniform_actual_last_kernel_dirichlet
  obtain ⟨D, hD, htransfer⟩ := exists_actual_joint_energy_transfer_constants
  let Y : ℝ := absorptionScale D
  have hY : 4 ≤ Y := absorptionScale_ge_four D
  obtain ⟨C, hC, henergy⟩ := htransfer Y hY
  refine ⟨n0, h0, paddedGraphGap C, paddedGraphGap_pos C hC, ?_⟩
  intro n hn f heven hzero
  have hz := last_congruenceAverage_actualHilbert_zero n Y hY f hzero
  have hhigh := hgap (n + 1) hn (actualHilbert n Y hY f)
    (by simpa only [Nat.add_sub_cancel] using hz)
  have hlower : (1 / 768 : ℝ) * (∑ x : OriginalGroup n, (f x) ^ 2) ≤
      ‖gradientProjection _ (actualHilbert n Y hY f)‖ ^ 2 := by
    calc
      _ = (1 / 16 : ℝ) * ((1 / 48 : ℝ) * ∑ x : OriginalGroup n, (f x) ^ 2) := by ring
      _ ≤ (1 / 16 : ℝ) * ‖scalarInclusion _ (actualHilbert n Y hY f)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (actualHilbert_scalar_lower n Y hY f heven) (by norm_num)
      _ ≤ _ := hhigh
  exact absorb_radial_error D C _ _ _ hD hC
    (Finset.sum_nonneg (fun x _ => sq_nonneg (f x))) (rawEnergy_nonneg _ _)
    hlower (henergy n f).2

end
end GraphInterpolation.ConcreteEvenNewGraphGapV1
