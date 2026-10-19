import FractionalDimension.NativeRecipeRawBoundsV1
import FractionalDimension.OriginalFiveSameFamilyV1

/-! SOURCE_NOT_COMPILED. Append raw native weight and indexed participation to
ONE existing original-Gamma quantum family. The same R/W/C/M/P are retained.
The certified ceiling is still a distance LOWER sequence; actual ordinary
parameters, all-operator minima and localization remain the original conclusions.
Only the number of ADDED raw pair rows is bounded linearly; no total raw
count is inferred from the deduplicated Q or from nonzero BASE rows.
-/
namespace FractionalDimension.NativeSameFamilyRawLDPCV1

open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC
open scoped Classical
noncomputable section
universe u

/-- No gap, count, orthogonality or row-coverage certificate is a final input. -/
theorem exists_same_original_quantum_family_with_raw_LDPC {beta : ℝ} (hb : 2 < beta) :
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
        (∀ m, NativeCSSPurity.PurePresentation (P m).presentation) ∧
        FullLDPCValueRangeWitness C P ∧
        RawNativeLDPCBounds C P (recipeRawOccurrenceBound R D W + 1) ∧
        (∀ m, (P m).presentation.generatorCount ≤
          recipeBaseGeneratorCount R D W a b invI invJ m + C.n m * (recipeRawOccurrenceBound R D W + 1)) := by
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull⟩ :=
    OriginalFiveSameFamilyV1.exists_same_original_quantum_family.{u} hb
  refine ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction,
    hformula, joint, quantum, hpure, hfull, ?_, ?_⟩
  · exact native_recipe_raw_LDPC_bounds hb R D W a b invI invJ hfull
  · intro m
    exact (native_recipe_added_rows_le hb R D W a b invI invJ m).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)

end
end FractionalDimension.NativeSameFamilyRawLDPCV1
