import InitialGap.CanonicalMultiplicity

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

/-- Unrestricted nonnegative unfolding for the actual SL₂ action, with central multiplicity. -/
theorem modular_unfolding_twice (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    (∑' g : IntegralGroup, ∫⁻ z in ModularGroup.fd, f (g • z) ∂halfPlaneArea) =
      2 * ∫⁻ z, f z ∂halfPlaneArea := by
  let F : IntegralGroup → ℍ → ℝ≥0∞ := fun g z =>
    ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞)) (g⁻¹ • z) * f z
  have hF (g : IntegralGroup) : Measurable (F g) :=
    ((measurable_const.indicator modularFD_measurable).comp (action_measurable g⁻¹)).mul hf
  have hi (g : IntegralGroup) :
      (∫⁻ z in ModularGroup.fd, f (g • z) ∂halfPlaneArea) = ∫⁻ z, F g z ∂halfPlaneArea := by
    rw [← (action_area_preserving g).lintegral_comp (hF g)]
    have he : (fun z => F g (g • z)) = ModularGroup.fd.indicator (fun z => f (g • z)) := by
      funext z
      change ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞)) (g⁻¹ • (g • z)) *
        f (g • z) = _
      rw [inv_smul_smul]
      by_cases hz : z ∈ ModularGroup.fd <;> simp [hz]
    rw [he, lintegral_indicator modularFD_measurable]
  simp_rw [hi]
  rw [← lintegral_tsum (fun g => (hF g).aemeasurable)]
  have he : (fun z => ∑' g, F g z) =ᵐ[halfPlaneArea] (fun z => 2 * f z) := by
    filter_upwards [modular_multiplicity_two] with z hz
    change (∑' g : IntegralGroup, ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞))
      (g⁻¹ • z) * f z) = _
    rw [ENNReal.tsum_mul_right]
    have hinv := (Equiv.inv IntegralGroup).tsum_eq
      (fun g : IntegralGroup => ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞)) (g • z))
    change (∑' g : IntegralGroup, ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞))
      (g⁻¹ • z)) = _ at hinv
    rw [hinv, hz]
  rw [lintegral_congr_ae he, lintegral_const_mul _ hf]

/-- Exact central normalization; infinity is allowed and needs no convergence premise. -/
theorem modular_unfolding (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    (1/2 : ℝ≥0∞) * (∑' g : IntegralGroup,
      ∫⁻ z in ModularGroup.fd, f (g • z) ∂halfPlaneArea) =
      ∫⁻ z, f z ∂halfPlaneArea := by
  rw [modular_unfolding_twice f hf, ← mul_assoc]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Actual principal subgroup sum, defined without any convergence hypothesis. -/
def principalPeriodization (N : ℕ) (f : ℍ → ℝ≥0∞) (z : ℍ) : ℝ≥0∞ :=
  ∑' h : CongruenceSubgroup.Gamma N, f (h • z)

instance principalCountable (N : ℕ) : Countable (CongruenceSubgroup.Gamma N) :=
  Subtype.val_injective.countable

theorem principalPeriodization_measurable (N : ℕ) (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (principalPeriodization N f) :=
  Measurable.ennreal_tsum (fun h => hf.comp (action_measurable h.val))

/-- Right multiplication reindexes the genuine subgroup sum. -/
theorem principalPeriodization_invariant (N : ℕ) (f : ℍ → ℝ≥0∞)
    (h : CongruenceSubgroup.Gamma N) (z : ℍ) :
    principalPeriodization N f (h • z) = principalPeriodization N f z := by
  unfold principalPeriodization
  simp_rw [← mul_smul]
  exact (Equiv.mulRight h).tsum_eq (fun k : CongruenceSubgroup.Gamma N => f (k • z))

/-- Periodization descends to the actual orbit quotient, with representative independence proved. -/
def quotientPeriodization (N : ℕ) (f : ℍ → ℝ≥0∞) : PrincipalSurface N → ℝ≥0∞ :=
  Quotient.lift (principalPeriodization N f) (by
    intro z w hzw
    obtain ⟨h,hh⟩ := hzw
    rw [← hh]
    exact principalPeriodization_invariant N f h w)

@[simp] theorem quotientPeriodization_projection (N : ℕ) (f : ℍ → ℝ≥0∞) (z : ℍ) :
    quotientPeriodization N f (principalProjection N z) = principalPeriodization N f z := rfl

theorem quotientPeriodization_measurable (N : ℕ) (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (quotientPeriodization N f) :=
  measurable_from_quotient.mpr (principalPeriodization_measurable N f hf)

end
end InitialGap.CanonicalUnfolding20261016
