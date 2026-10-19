import InitialGap.CanonicalBoundary
import Mathlib.Data.Countable.Basic

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

instance integralGroupCountable : Countable IntegralGroup := by
  haveI : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact (Subtype.val_injective (p := fun m : Matrix (Fin 2) (Fin 2) ℤ => m.det = 1)).countable

lemma centre_distinct : (1 : IntegralGroup) ≠ -1 := by
  intro h
  have hh := congrArg (fun g : IntegralGroup => g 0 0) h
  norm_num at hh

/-- All translates of all closed-cell boundaries are simultaneously negligible. -/
theorem ae_all_cells_interior : ∀ᵐ z ∂halfPlaneArea, ∀ g : IntegralGroup,
    g • z ∈ ModularGroup.fd ↔ g • z ∈ ModularGroup.fdo := by
  apply ae_all_iff.mpr
  intro g
  exact (action_area_preserving g).quasiMeasurePreserving.ae modular_fd_ae_interior

/-- A generic point belongs to precisely the two centrally equal modular cells. -/
theorem ae_cell_pair : ∀ᵐ z ∂halfPlaneArea, ∃ g : IntegralGroup,
    ∀ h : IntegralGroup, h • z ∈ ModularGroup.fd ↔ h = g ∨ h = -g := by
  filter_upwards [ae_all_cells_interior] with z hz
  obtain ⟨g,hg⟩ := modular_reduction z
  refine ⟨g, fun h => ?_⟩
  constructor
  · intro hh
    have hw : (h * g⁻¹) • (g • z) ∈ ModularGroup.fdo := by
      simpa only [mul_smul, inv_smul_smul] using (hz h).mp hh
    rcases interior_matrix_unique ((hz g).mp hg) hw with he | he
    · left; have := congrArg (fun a : IntegralGroup => a * g) he; simpa using this
    · right; have := congrArg (fun a : IntegralGroup => a * g) he; simpa using this
  · rintro (rfl | rfl)
    · exact hg
    · simpa only [ModularGroup.SL_neg_smul] using hg

/-- The SL₂(ℤ)-indexed closed modular-cell multiplicity is two almost everywhere. -/
theorem modular_multiplicity_two : ∀ᵐ z ∂halfPlaneArea,
    (∑' g : IntegralGroup, ModularGroup.fd.indicator (fun _ => (1 : ℝ≥0∞)) (g • z)) = 2 := by
  classical
  filter_upwards [ae_cell_pair] with z hz
  obtain ⟨g,hg⟩ := hz
  have hne : g ≠ -g := by
    intro he
    have hh := congrArg (fun a : IntegralGroup => a * g⁻¹) he
    exact centre_distinct (by simpa using hh)
  rw [tsum_eq_sum (s := {g,-g})]
  · rw [Finset.sum_pair hne]
    rw [Set.indicator_of_mem ((hg g).mpr (Or.inl rfl)),
      Set.indicator_of_mem ((hg (-g)).mpr (Or.inr rfl))]
    norm_num
  · intro h hh
    apply Set.indicator_of_notMem
    rw [hg]
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hh

end
end InitialGap.CanonicalUnfolding20261016
