import InitialGap.PrincipalCompactBundleMass
import InitialGap.CompactQuotientDiagonal
import InitialGap.PrincipalHilbertNonescape

/-! Actual low-energy mass in one compact bundle, with its radius and positive
constant chosen before all levels. The original WithLp2 domain and measure stay fixed. -/
noncomputable section
open Set MeasureTheory Topology
set_option maxHeartbeats 2000000
namespace InitialGap.PrincipalUniformCompactMass20261016
open AnalyticDensity20261016 CompactContinuation20261016
open PrincipalFixedCuspCore20261016 PrincipalCompactBundleMass20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalHilbertNonescape20261016

def lowEnergyMassConstant (δ : ℝ) : ℝ :=
  (1-8*δ)/(1+32*CuspHardy.cutoffC^2)

lemma lowEnergyMassConstant_pos (δ : ℝ) (hδ : δ < 1/8) : 0 < lowEnergyMassConstant δ := by
  apply div_pos
  · linarith
  · positivity

/-- The radius is even independent of the energy threshold delta. -/
theorem exists_uniform_low_energy_compact_mass :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
        ∀ u : HilbertDomain N, ‖scalarInclusion N u‖^2 = 1 →
          ‖gradientProjection N u‖^2 ≤ δ →
          c ≤ ∫ q, (scalarInclusion N u q)^2 ∂compactBundleMeasure N D := by
  obtain ⟨D, hD, hdom⟩ := exists_uniform_fixedHead_measure_domination 1
  refine ⟨D, hD, ?_⟩
  intro δ _hδ0 hδ
  refine ⟨lowEnergyMassConstant δ, lowEnergyMassConstant_pos δ hδ, ?_⟩
  intro N _ _ u hmass henergy
  have hA : 0 < 1+32*CuspHardy.cutoffC^2 := by positivity
  have hlower : lowEnergyMassConstant δ ≤ ‖coreRestriction N 1 (scalarInclusion N u)‖^2 := by
    have h := actual_hilbert_nonescape N 1 le_rfl u
    rw [hmass] at h
    apply (div_le_iff₀ hA).mpr
    nlinarith only [h, henergy]
  have hint : Integrable (fun q => (scalarInclusion N u q)^2) (principalBundleMeasure N) := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      (L2.integrable_inner (𝕜 := ℝ) (scalarInclusion N u) (scalarInclusion N u))
  have hcompactInt : Integrable (fun q => (scalarInclusion N u q)^2)
      (compactBundleMeasure N D) := hint.mono_measure (compactBundleMeasure_le_principal N D)
  have hmono := integral_mono_measure (hdom N)
    (Filter.Eventually.of_forall (fun q => sq_nonneg (scalarInclusion N u q))) hcompactInt
  exact hlower.trans (by simpa only [coreRestriction_norm_sq] using hmono)

/-- A concrete fixed sub-threshold corollary, with both constants before all levels. -/
theorem exists_uniform_sixteenth_energy_compact_mass :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)], ∀ u : HilbertDomain N,
        ‖scalarInclusion N u‖^2 = 1 → ‖gradientProjection N u‖^2 ≤ 1/16 →
          c ≤ ∫ q, (scalarInclusion N u q)^2 ∂compactBundleMeasure N D := by
  obtain ⟨D, hD, h⟩ := exists_uniform_low_energy_compact_mass
  obtain ⟨c, hc, hbound⟩ := h (1/16) (by norm_num) (by norm_num)
  exact ⟨D, hD, c, hc, hbound⟩

end InitialGap.PrincipalUniformCompactMass20261016
