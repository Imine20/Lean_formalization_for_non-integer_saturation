import InitialGap.CanonicalUnfolding

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

/-- Explicit left-coset decomposition with the exact representatives used by the bundle. -/
def principalCosetEquiv (N : ℕ) :
    ((IntegralGroup ⧸ CongruenceSubgroup.Gamma N) × CongruenceSubgroup.Gamma N) ≃ IntegralGroup :=
  Equiv.ofBijective (fun p => p.1.out * p.2.val) (by
    constructor
    · rintro ⟨c,h⟩ ⟨d,k⟩ he
      have hc : (QuotientGroup.mk (c.out * h.val) : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) = c := by
        rw [QuotientGroup.mk_mul_of_mem _ h.property]; exact Quotient.out_eq' c
      have hd : (QuotientGroup.mk (d.out * k.val) : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) = d := by
        rw [QuotientGroup.mk_mul_of_mem _ k.property]; exact Quotient.out_eq' d
      have hcd : c = d := hc.symm.trans ((congrArg QuotientGroup.mk he).trans hd)
      subst d
      have hhk : h = k := Subtype.ext (mul_left_cancel he)
      subst k; rfl
    · intro g
      obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma N) g
      refine ⟨(QuotientGroup.mk g,h⁻¹), ?_⟩
      change (QuotientGroup.mk g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N).out * (h.val)⁻¹ = g
      rw [hh, mul_inv_cancel_right])

lemma principalCosetEquiv_apply (N : ℕ)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (h : CongruenceSubgroup.Gamma N) :
    principalCosetEquiv N (c,h) = c.out * h := rfl

lemma principalPeriodization_inverse (N : ℕ) (f : ℍ → ℝ≥0∞) (z : ℍ) :
    principalPeriodization N f z = ∑' h : CongruenceSubgroup.Gamma N, f (h⁻¹ • z) := by
  exact ((Equiv.inv (CongruenceSubgroup.Gamma N)).tsum_eq (fun h => f (h • z))).symm

/-- Genuine infinite principal periodization unfolds through the actual finite cell bundle.
The normalization is forced by the proved central multiplicity two. -/
theorem principal_unfolding (N : ℕ) [NeZero N] (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, quotientPeriodization N f q ∂principalBundleMeasure N =
      ∫⁻ z, f z ∂halfPlaneArea := by
  rw [principalBundle_lintegral N _ (quotientPeriodization_measurable N f hf)]
  have hi (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :
      (∫⁻ z in ModularGroup.fd, quotientPeriodization N f (bundleMap N c.out z) ∂halfPlaneArea) =
      ∑' h : CongruenceSubgroup.Gamma N,
        ∫⁻ z in ModularGroup.fd, f ((c.out * h)⁻¹ • z) ∂halfPlaneArea := by
    change (∫⁻ z in ModularGroup.fd, principalPeriodization N f (c.out⁻¹ • z) ∂halfPlaneArea) = _
    simp_rw [principalPeriodization_inverse, mul_inv_rev, mul_smul]
    exact lintegral_tsum (fun h => (hf.comp
      ((action_measurable (h.val⁻¹)).comp (action_measurable c.out⁻¹))).aemeasurable)
  simp_rw [hi]
  rw [← tsum_fintype (L := SummationFilter.unconditional _) (fun c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N =>
    ∑' h : CongruenceSubgroup.Gamma N,
      ∫⁻ z in ModularGroup.fd, f ((c.out * h)⁻¹ • z) ∂halfPlaneArea)]
  have he := (principalCosetEquiv N).tsum_eq
    (fun g : IntegralGroup => ∫⁻ z in ModularGroup.fd, f (g⁻¹ • z) ∂halfPlaneArea)
  change (∑' p : (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) × CongruenceSubgroup.Gamma N,
    ∫⁻ z in ModularGroup.fd, f ((p.1.out * p.2.val)⁻¹ • z) ∂halfPlaneArea) = _ at he
  rw [ENNReal.tsum_prod (f := fun (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N)
    (h : CongruenceSubgroup.Gamma N) =>
      ∫⁻ z in ModularGroup.fd, f ((c.out * h.val)⁻¹ • z) ∂halfPlaneArea)] at he
  rw [he]
  have hinv := (Equiv.inv IntegralGroup).tsum_eq
    (fun g : IntegralGroup => ∫⁻ z in ModularGroup.fd, f (g • z) ∂halfPlaneArea)
  change (∑' g : IntegralGroup, ∫⁻ z in ModularGroup.fd, f (g⁻¹ • z) ∂halfPlaneArea) = _ at hinv
  rw [hinv]
  exact modular_unfolding f hf

end
end InitialGap.CanonicalUnfolding20261016
