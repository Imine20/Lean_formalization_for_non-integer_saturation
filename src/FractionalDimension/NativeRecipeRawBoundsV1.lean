import FractionalDimension.NativeRawStarOccurrenceV1
import FractionalDimension.StarAddedCountV1
import FractionalDimension.SameFamilyFullLDPC

/-! SOURCE_NOT_COMPILED. Raw indexed bounds for the actual fixed recipe.
The original local witness discharges all orthogonality and full-support inputs.
Only weight is transported by equality of generator VALUE ranges. Raw occurrence
counts are proved on the original native P, with duplicate indices retained.
-/
namespace FractionalDimension.NativeSameFamilyRawLDPCV1

open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open NativeCarrierCenterFibersV1 SameFamilyFullLDPC
open scoped Classical BigOperators
noncomputable section

/-- Fixed before m: no layer, group cardinal, routing map or encoding input occurs. -/
def recipeCenterMultiplicity {beta : ℝ} (R : Recipe beta) (D : ℕ) (W : Witness D) : ℕ :=
  nativeCenterMultiplicity
    (I := Fin (1024 * D)) (J := Fin (1024 * D))
    (U := Fin (Module.finrank F2 W.CA)) (V := Fin (Module.finrank F2 W.CB))
    (R := Fin (Module.finrank F2 (GKDistance.binaryDual W.CA)))
    (ZLoc := Fin (Module.finrank F2 (GKDistance.binaryDual W.CB))) R.ell

/-- The exact B+2AB bound with B=4A, before every family layer. -/
def recipeRawOccurrenceBound {beta : ℝ} (R : Recipe beta) (D : ℕ) (W : Witness D) : ℕ :=
  let A := recipeCenterMultiplicity R D W
  4 * A + 2 * A * (4 * A)

theorem recipeRawOccurrenceBound_eq {beta : ℝ} (R : Recipe beta) (D : ℕ) (W : Witness D) :
    recipeRawOccurrenceBound R D W =
      4 * recipeCenterMultiplicity R D W + 8 * (recipeCenterMultiplicity R D W) ^ 2 := by
  dsimp only [recipeRawOccurrenceBound]
  ring

/-- A value-invariant property transfers; no indexed participation is transferred. -/
theorem native_weights_of_full_range {C : StabilizerFamily} {P : PresentationFamily C}
    (h : FullLDPCValueRangeWitness C P) :
    ∃ H : ℝ, 0 < H ∧ ∀ m (j : Fin (P m).presentation.generatorCount),
      (pauliWeight ((P m).presentation.generator j) : ℝ) ≤ H := by
  obtain ⟨Q, H, _, hH, _, hRange, _, _, _, _, hWeight, _⟩ := h
  refine ⟨H, hH, ?_⟩
  intro m j
  have hmem : (P m).presentation.generator j ∈ Set.range (Q m).generator := by
    rw [hRange m]
    exact Set.mem_range_self j
  obtain ⟨k, hk⟩ := hmem
  simpa only [hk] using hWeight m k

/-- Two ordinary LDPC bounds on the original raw list, without a raw-count-size claim. -/
def RawNativeLDPCBounds (C : StabilizerFamily) (P : PresentationFamily C) (K : ℕ) : Prop :=
  0 < K ∧ ∃ H : ℝ, 0 < H ∧
    (∀ m (j : Fin (P m).presentation.generatorCount),
      (pauliWeight ((P m).presentation.generator j) : ℝ) ≤ H) ∧
    (∀ m (q : Fin (C.n m)),
      Nat.card {j : Fin (P m).presentation.generatorCount //
        nonidentityAt ((P m).presentation.generator j) q} ≤ K)

section FixedRecipe
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024 * D) ≃ Fin (1024 * D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

/-- Original BASE length, not a distinct-value replacement. Zero rows remain. -/
def recipeBaseGeneratorCount (m : ℕ) : ℕ :=
  (nativeBasePresentation (R.S m) R.ell (a m) (b m) invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B).generatorCount

/-- Every original raw Star occurrence is counted, with all local premises discharged. -/
theorem native_recipe_raw_occurrence_card_le (m : ℕ) (q : Fin ((C0).n m)) :
    Nat.card {j : Fin (P0 m).presentation.generatorCount //
      nonidentityAt ((P0 m).presentation.generator j) q} ≤ recipeRawOccurrenceBound R D W := by
  classical
  have h := nativeStar_occurrence_card_le (R.S m) R.ell (a m) (b m) invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full q
  set_option backward.isDefEq.respectTransparency false in
    simpa only [ActualLocalizedPhysicalScale.nativePresentation,
      ConcreteFamily.specifiedPresentation, ConcreteFamily.actualStarPresentation,
      recipeRawOccurrenceBound, recipeCenterMultiplicity, nativeBaseOccurrenceBound] using h

/-- The original raw completion adds at most n times one fixed constant. -/
theorem native_recipe_added_rows_le (m : ℕ) :
    (P0 m).presentation.generatorCount ≤
      recipeBaseGeneratorCount R D W a b invI invJ m + (C0).n m * recipeRawOccurrenceBound R D W := by
  classical
  exact GeneratingPresentation.starCompletion_generatorCount_le_add_of_occurrence
    (nativeBasePresentation (R.S m) R.ell (a m) (b m) invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B)
    (nativeBaseCenter (R.S m) R.ell (a m) (b m) invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B)
    (recipeRawOccurrenceBound R D W)
    (fun q => native_recipe_raw_occurrence_card_le hb R D W a b invI invJ m q)

/-- The witness here is an intermediate value-range result, derived by the final caller. -/
theorem native_recipe_raw_LDPC_bounds (h : FullLDPCValueRangeWitness C0 P0) :
    RawNativeLDPCBounds C0 P0 (recipeRawOccurrenceBound R D W + 1) := by
  obtain ⟨H, hH, hWeight⟩ := native_weights_of_full_range h
  refine ⟨Nat.succ_pos _, H, hH, hWeight, ?_⟩
  intro m q
  exact (native_recipe_raw_occurrence_card_le hb R D W a b invI invJ m q).trans
    (Nat.le_succ _)

end FixedRecipe
end
end FractionalDimension.NativeSameFamilyRawLDPCV1
