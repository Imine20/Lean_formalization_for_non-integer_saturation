import FractionalDimension.OriginalFiveSameFamilyV1
import FractionalDimension.ActualSameFamilyRecovery

/-!
SOURCE_ONLY_NOT_COMPILED. Append actual retained-to-original CPTP recovery to
ONE family already selected by the original-five final theorem. The existing
factory is called exactly once; no new ambient-gap or recovery premise is added.
All prior joint, dimension, distance, purity and complete-range LDPC conclusions
are retained for the same literal matrices and native presentation.
-/
namespace FractionalDimension.OriginalFiveSameFamilyCPTPV1
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC
open scoped Classical
noncomputable section
universe u v

theorem exists_same_original_quantum_family_cptp {beta : ℝ} (hb : 2 < beta) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024 * D) ≃ Fin (1024 * D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let M := ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let P := ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density * (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ) * ((R.S m).length : ℝ)⌉₊) ∧
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) ∧
        QuantumInterpretation M construction.has_logical ∧
        ActualSameFamilyRecovery.FamilyRecovery.{v} M construction.has_logical ∧
        (∀ m, NativeCSSPurity.PurePresentation (P m).presentation) ∧
        FullLDPCValueRangeWitness C P := by
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
      hformula, joint, quantum, hpure, hldpc⟩ :=
    OriginalFiveSameFamilyV1.exists_same_original_quantum_family.{u} hb
  exact ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum,
    ActualSameFamilyRecovery.familyRecovery.{v}
      (ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B)
      construction.has_logical,
    hpure, hldpc⟩

end
end FractionalDimension.OriginalFiveSameFamilyCPTPV1
