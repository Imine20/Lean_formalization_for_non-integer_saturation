import InitialGap.PrincipalDeckHilbert

noncomputable section
open scoped BigOperators
namespace Auxiliary.FiniteHilbertAverage20261016
variable {G H : Type*} [Group G] [Fintype G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Genuine finite averaging of a norm-preserving linear action. -/
def average (ρ : G →* (H ≃ₗᵢ[ℝ] H)) : H →L[ℝ] H :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (ρ g).toLinearIsometry.toContinuousLinearMap

lemma average_apply (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (u : H) :
    average ρ u = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g u := by
  simp [average]

omit [Fintype G] in
lemma action_mul (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (g h : G) (u : H) :
    ρ (g*h) u = ρ g (ρ h u) := by
  rw [map_mul]
  rfl

/-- The actual average is invariant, by a bijective reindexing of the whole finite group. -/
theorem average_invariant (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (g : G) (u : H) :
    ρ g (average ρ u) = average ρ u := by
  rw [average_apply, map_smul, map_sum]
  congr 1
  simp_rw [← action_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => ρ h u)

/-- Actual fixed vectors, rather than a supplied projection certificate, are retained. -/
theorem average_fixed (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (u : H)
    (hu : ∀ g : G, ρ g u = u) : average ρ u = u := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [average_apply]
  simp only [hu, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

 theorem average_idempotent (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (u : H) :
    average ρ (average ρ u) = average ρ u :=
  average_fixed ρ _ (fun g => average_invariant ρ g u)

/-- Right invariance keeps the order of the possibly noncommutative group. -/
theorem average_action (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (g : G) (u : H) :
    average ρ (ρ g u) = average ρ u := by
  rw [average_apply, average_apply]
  congr 1
  simp_rw [← action_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h : G => ρ h u)

 theorem average_norm_le (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (u : H) :
    ‖average ρ u‖ ≤ ‖u‖ := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : 0 ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [average_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  calc
    (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, ρ g u‖ ≤
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ρ g u‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn
    _ = ‖u‖ := by
      simp only [LinearIsometryEquiv.norm_map, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

 theorem average_opNorm_le (ρ : G →* (H ≃ₗᵢ[ℝ] H)) : ‖average ρ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun u => by
    simpa only [one_mul] using average_norm_le ρ u)

 theorem average_eq_zero_of_sub (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (u : H) :
    average ρ (u-average ρ u) = 0 := by
  rw [map_sub, average_idempotent, sub_self]

end Auxiliary.FiniteHilbertAverage20261016

namespace InitialGap.PrincipalDeckAverage20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open PrincipalDeckHilbert20261016 Auxiliary.FiniteHilbertAverage20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- Average of the PROVED actual deck action on the SAME original completed form domain. -/
def deckAverage : HilbertDomain N →L[ℝ] HilbertDomain N :=
  average (quotientHilbertDeckRepresentation N)

 theorem deckAverage_invariant (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N)
    (u : HilbertDomain N) :
    quotientHilbertDeckRepresentation N g (deckAverage N u) = deckAverage N u :=
  average_invariant _ g u

 theorem deckAverage_fixed (u : HilbertDomain N)
    (hu : ∀ g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
      quotientHilbertDeckRepresentation N g u = u) : deckAverage N u = u :=
  average_fixed _ u hu

 theorem deckAverage_idempotent (u : HilbertDomain N) :
    deckAverage N (deckAverage N u) = deckAverage N u := average_idempotent _ u

 theorem deckAverage_norm_le (u : HilbertDomain N) : ‖deckAverage N u‖ ≤ ‖u‖ :=
  average_norm_le _ u

 theorem deckAverage_opNorm_le : ‖deckAverage N‖ ≤ 1 := average_opNorm_le _

 theorem deckAverage_complement_kernel (u : HilbertDomain N) :
    deckAverage N (u-deckAverage N u) = 0 := average_eq_zero_of_sub _ u

end InitialGap.PrincipalDeckAverage20261016
