import InitialGap.PrincipalBundle

noncomputable section
open UpperHalfPlane MeasureTheory
open scoped ENNReal BigOperators
namespace InitialGap.PrincipalDeckMeasure20261016
open AnalyticDensity20261016

local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- The ACTUAL integral deck map, descended through the original normal congruence action. -/
def deckMap (N : ℕ) (g : IntegralGroup) : PrincipalSurface N → PrincipalSurface N :=
  Quotient.lift (fun z : ℍ => principalProjection N (g • z)) (by
    intro a b hab
    obtain ⟨h,hh⟩ := hab
    change (h.val : IntegralGroup) • b = a at hh
    apply Quotient.sound
    change ∃ k : CongruenceSubgroup.Gamma N, k • (g • b) = g • a
    refine ⟨⟨g * h.val * g⁻¹,(CongruenceSubgroup.Gamma_normal N).conj_mem h.val h.property g⟩,?_⟩
    change (g * h.val * g⁻¹) • (g • b) = g • a
    simpa only [mul_smul,inv_smul_smul] using congrArg (fun w : ℍ => g • w) hh)

theorem deckMap_projection (N : ℕ) (g : IntegralGroup) (z : ℍ) :
    deckMap N g (principalProjection N z) = principalProjection N (g • z) := rfl

theorem deckMap_one (N : ℕ) (q : PrincipalSurface N) : deckMap N 1 q = q := by
  induction q using Quotient.inductionOn with
  | h z =>
      change principalProjection N (1 • z) = principalProjection N z
      rw [one_smul]

theorem deckMap_mul (N : ℕ) (g h : IntegralGroup) (q : PrincipalSurface N) :
    deckMap N (g*h) q = deckMap N g (deckMap N h q) := by
  induction q using Quotient.inductionOn with
  | h z =>
      change principalProjection N ((g*h) • z) = principalProjection N (g • (h • z))
      rw [mul_smul]

/-- The inverse-sheet convention forces right multiplication by g inverse. -/
theorem deckMap_bundle (N : ℕ) (g h : IntegralGroup) (z : ℍ) :
    deckMap N g (bundleMap N h z) = bundleMap N (h*g⁻¹) z := by
  simp only [bundleMap,deckMap_projection,mul_inv_rev,inv_inv,mul_smul]

theorem deckMap_bundle_coset (N : ℕ) (g : IntegralGroup)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (z : ℍ) :
    deckMap N g (bundleMap N c.out z) =
      bundleMap N ((c * QuotientGroup.mk g⁻¹).out) z := by
  have hk : (QuotientGroup.mk (c.out*g⁻¹) : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) =
      c * QuotientGroup.mk g⁻¹ := by
    rw [QuotientGroup.mk_mul]
    exact congrArg (fun a : IntegralGroup ⧸ CongruenceSubgroup.Gamma N =>
      a * QuotientGroup.mk g⁻¹) (QuotientGroup.out_eq' c)
  rw [deckMap_bundle]
  have he := congrFun (bundleMap_out N (c.out*g⁻¹)) z
  rw [hk] at he
  exact he.symm

theorem deckMap_measurable (N : ℕ) (g : IntegralGroup) : Measurable (deckMap N g) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun z : ℍ => principalProjection N (g • z))
  exact (principalProjection_measurable N).comp (action_measurable g)

/-- Exact finite-coset reindexing preserves the ORIGINAL canonical integral, including 1/2. -/
theorem deckMap_lintegral (N : ℕ) [NeZero N] (g : IntegralGroup)
    (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F (deckMap N g q) ∂principalBundleMeasure N) =
      ∫⁻ q, F q ∂principalBundleMeasure N := by
  rw [principalBundle_lintegral N (fun q => F (deckMap N g q))
      (hF.comp (deckMap_measurable N g)),
    principalBundle_lintegral N F hF]
  simp_rw [deckMap_bundle_coset]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk g⁻¹ : IntegralGroup ⧸ CongruenceSubgroup.Gamma N))
    (fun c => ∫⁻ z in ModularGroup.fd, F (bundleMap N c.out z) ∂halfPlaneArea)

/-- Canonical measure preservation is proved, never provided as a deck-action certificate. -/
theorem deckMap_measurePreserving (N : ℕ) [NeZero N] (g : IntegralGroup) :
    MeasurePreserving (deckMap N g) (principalBundleMeasure N) (principalBundleMeasure N) := by
  refine ⟨deckMap_measurable N g,?_⟩
  apply Measure.ext_of_lintegral (principalBundleMeasure N)
  intro F hF
  rw [lintegral_map hF (deckMap_measurable N g)]
  exact deckMap_lintegral N g F hF

end InitialGap.PrincipalDeckMeasure20261016
