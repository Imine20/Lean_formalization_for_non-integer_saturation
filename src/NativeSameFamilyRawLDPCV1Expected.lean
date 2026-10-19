import FractionalDimension.OriginalFiveSameFamilyRawLDPCV1

/-! Handwritten literal types and exact axiom-report requests. SOURCE_NOT_COMPILED. -/
namespace FractionalDimension.NativeSameFamilyRawLDPCV1.Expected
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC
open NativeSameFamilyRawLDPCV1
open scoped Classical
noncomputable section
universe u

example {n : ℕ} (p : Pauli n) (hp : p ≠ 0) :
    ∃ q : Fin n, nonidentityAt p q :=
  GeneratingPresentation.pauli_exists_active_of_ne_zero p hp

example {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V) (K : ℕ)
    (hK : ∀ q : Fin n,
      Nat.card {j : Fin (P.starCompletion center).generatorCount //
        nonidentityAt ((P.starCompletion center).generator j) q} ≤ K) :
    Nat.card (GeneratingPresentation.StarPair P center) ≤ n * K :=
  GeneratingPresentation.starPair_card_le_of_completion_occurrence P center K hK

example {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V) :
    (P.starCompletion center).generatorCount =
      P.generatorCount + Nat.card (GeneratingPresentation.StarPair P center) :=
  GeneratingPresentation.starCompletion_generatorCount_eq P center

example {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V) (K : ℕ)
    (hK : ∀ q : Fin n,
      Nat.card {j : Fin (P.starCompletion center).generatorCount //
        nonidentityAt ((P.starCompletion center).generator j) q} ≤ K) :
    (P.starCompletion center).generatorCount ≤ P.generatorCount + n * K :=
  GeneratingPresentation.starCompletion_generatorCount_le_add_of_occurrence P center K hK

example {beta : ℝ} (R : Recipe beta) (D : ℕ) (W : Witness D) :
    recipeRawOccurrenceBound R D W =
      4 * recipeCenterMultiplicity R D W + 8 * (recipeCenterMultiplicity R D W) ^ 2 :=
  recipeRawOccurrenceBound_eq R D W

example {C : StabilizerFamily} {P : PresentationFamily C}
    (h : FullLDPCValueRangeWitness C P) :
    ∃ H : ℝ, 0 < H ∧ ∀ m (j : Fin (P m).presentation.generatorCount),
      (pauliWeight ((P m).presentation.generator j) : ℝ) ≤ H :=
  native_weights_of_full_range h

section Fixed
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024 * D) ≃ Fin (1024 * D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

example (m : ℕ) (q : Fin ((C0).n m)) :
    Nat.card {j : Fin (P0 m).presentation.generatorCount //
      nonidentityAt ((P0 m).presentation.generator j) q} ≤ recipeRawOccurrenceBound R D W :=
  native_recipe_raw_occurrence_card_le hb R D W a b invI invJ m q

example (m : ℕ) :
    (P0 m).presentation.generatorCount ≤
      recipeBaseGeneratorCount R D W a b invI invJ m + (C0).n m * recipeRawOccurrenceBound R D W :=
  native_recipe_added_rows_le hb R D W a b invI invJ m

example (h : FullLDPCValueRangeWitness C0 P0) :
    RawNativeLDPCBounds C0 P0 (recipeRawOccurrenceBound R D W + 1) :=
  native_recipe_raw_LDPC_bounds hb R D W a b invI invJ h
end Fixed

example {beta : ℝ} (hb : 2 < beta) :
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
          recipeBaseGeneratorCount R D W a b invI invJ m + C.n m * (recipeRawOccurrenceBound R D W + 1)) :=
  exists_same_original_quantum_family_with_raw_LDPC.{u} hb

#print axioms FractionalDimension.GeneratingPresentation.pauli_exists_active_of_ne_zero
#print axioms FractionalDimension.GeneratingPresentation.starPair_card_le_of_completion_occurrence
#print axioms FractionalDimension.GeneratingPresentation.starCompletion_generatorCount_eq
#print axioms FractionalDimension.GeneratingPresentation.starCompletion_generatorCount_le_add_of_occurrence
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.recipeCenterMultiplicity
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.recipeRawOccurrenceBound
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.recipeRawOccurrenceBound_eq
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.native_weights_of_full_range
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.RawNativeLDPCBounds
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.recipeBaseGeneratorCount
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.native_recipe_raw_occurrence_card_le
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.native_recipe_added_rows_le
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.native_recipe_raw_LDPC_bounds
#print axioms FractionalDimension.NativeSameFamilyRawLDPCV1.exists_same_original_quantum_family_with_raw_LDPC

end
end FractionalDimension.NativeSameFamilyRawLDPCV1.Expected
