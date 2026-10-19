import InitialGap.GlobalMeasure
import Mathlib.NumberTheory.Modular
import Mathlib.MeasureTheory.Group.FundamentalDomain

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.AnalyticDensity20261016
noncomputable section

abbrev IntegralGroup := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev PrincipalSurface (N : ℕ) := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma N) ℍ)

def principalProjection (N : ℕ) : ℍ → PrincipalSurface N := Quotient.mk (MulAction.orbitRel (CongruenceSubgroup.Gamma N) ℍ)

lemma principalProjection_measurable (N : ℕ) : Measurable (principalProjection N) :=
  measurable_quotient_mk' (s := MulAction.orbitRel (CongruenceSubgroup.Gamma N) ℍ)

lemma modularFD_measurable : MeasurableSet ModularGroup.fd := by
  apply IsClosed.measurableSet
  exact (isClosed_le continuous_const
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)

def bundleMap (N : ℕ) (g : IntegralGroup) (z : ℍ) : PrincipalSurface N :=
  principalProjection N (g⁻¹ • z)

lemma bundleMap_measurable (N : ℕ) (g : IntegralGroup) : Measurable (bundleMap N g) :=
  (principalProjection_measurable N).comp (action_measurable g⁻¹)

lemma principalProjection_smul (N : ℕ) (h : CongruenceSubgroup.Gamma N) (z : ℍ) :
    principalProjection N (h • z) = principalProjection N z := by
  apply Quotient.sound
  exact ⟨h, rfl⟩

/-- Changing the representative of a coset does not change the surface map. -/
lemma bundleMap_coset (N : ℕ) (g : IntegralGroup) (h : CongruenceSubgroup.Gamma N) :
    bundleMap N (g * h) = bundleMap N g := by
  funext z
  unfold bundleMap
  rw [mul_inv_rev, mul_smul]
  exact principalProjection_smul N h⁻¹ _

lemma bundleMap_out (N : ℕ) (g : IntegralGroup) :
    bundleMap N ((QuotientGroup.mk g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N).out) =
      bundleMap N g := by
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma N) g
  rw [hh, bundleMap_coset]

instance cosetFintype (N : ℕ) [NeZero N] : Fintype (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :=
  Fintype.ofFinite _

/-- The modular cell is the actual library closed fundamental domain. The
factor 1/2 is the intended central normalization of the SL₂ coset bundle.
Its identification with canonical quotient area remains a separate obligation.
No disjoint-translate or unfolding assertion is hidden in this definition. -/
def principalBundleMeasure (N : ℕ) [NeZero N] : Measure (PrincipalSurface N) :=
  (1/2 : ℝ≥0∞) • ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
    (halfPlaneArea.restrict ModularGroup.fd).map (bundleMap N c.out)

/-- Exact integration formula for the constructed finite modular-cell bundle. -/
theorem principalBundle_lintegral (N : ℕ) [NeZero N] (F : PrincipalSurface N → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ q, F q ∂principalBundleMeasure N =
      (1/2 : ℝ≥0∞) * ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ z in ModularGroup.fd, F (bundleMap N c.out z) ∂halfPlaneArea := by
  rw [principalBundleMeasure, lintegral_smul_measure, lintegral_finset_sum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  exact lintegral_map hF (bundleMap_measurable N c.out)

/-- Library modular reduction really covers the actual half-plane. -/
theorem modular_reduction (z : ℍ) : ∃ g : IntegralGroup, g • z ∈ ModularGroup.fd :=
  ModularGroup.exists_smul_mem_fd z

/-- Every actual principal orbit has a representative in the finite cell bundle. -/
theorem principalBundle_covers (N : ℕ) [NeZero N] (q : PrincipalSurface N) :
    ∃ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N, ∃ z ∈ ModularGroup.fd,
      bundleMap N c.out z = q := by
  obtain ⟨g,hg⟩ := modular_reduction q.out
  refine ⟨QuotientGroup.mk g, g • q.out, hg, ?_⟩
  rw [bundleMap_out]
  unfold bundleMap
  rw [inv_smul_smul]
  exact Quotient.out_eq' q

/-- Total mass of the finite bundle, with the central normalization explicit.
This does not assert a value or finiteness for the modular-cell area. -/
theorem principalBundle_mass (N : ℕ) [NeZero N] :
    principalBundleMeasure N Set.univ =
      (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
        halfPlaneArea ModularGroup.fd := by
  have h := principalBundle_lintegral N (fun _ => 1) measurable_const
  simpa [mul_assoc] using h

end
end InitialGap.AnalyticDensity20261016
