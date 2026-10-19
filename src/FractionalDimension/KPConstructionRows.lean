import FractionalDimension.KPLocalRows
import FractionalDimension.KPProductExpansion
import FractionalDimension.TannerSubdivisionDimension

/-! A single actual choice of local codes, expansion witnesses and minimal
full-support matrices, with positive encoded-rate consequences for the actual
seed and physical subdivision. Spectral existence and distance are separate. -/
namespace FractionalDimension.KPConstructionRows
open GKDistance GKLocalExistence KPLocalRows LocalCodes

structure Witness (d : ℕ) where
  positive : 1 ≤ d
  CA : Submodule F2 (Fin (1024*d) → F2)
  CB : Submodule F2 (Fin (1024*d) → F2)
  dimension_A : Module.finrank F2 CA = 256*d
  dimension_B : Module.finrank F2 CB = 768*d
  expansion : LocalExpansionInputs CA CB (1/33554432) (1024*d)
  rows : LocalRows CA CB

/-- The expansion and all four minimal full-support bases use the same pair. -/
theorem witness_nonempty (d : ℕ) (hd : 1 ≤ d) : Nonempty (Witness d) := by
  obtain ⟨CA, CB, ha, hb, hs, he⟩ := KPProductExpansion.exists_localExpansionInputs d hd
  have hdist : ∀ C : Submodule F2 (Fin (1024*d) → F2),
      (C = CA ∨ C = CB ∨ C = binaryDual CA ∨ C = binaryDual CB) →
      ∀ x ∈ C, x ≠ 0 → d < weight x := by
    intro C hC x hx hne
    have hstar : PropertyStar C (256*d) d := by
      rcases hC with h | h | h | h
      · simpa only [h] using hs.1
      · simpa only [h] using hs.2.1
      · simpa only [h] using hs.2.2.1
      · simpa only [h] using hs.2.2.2
    exact propertyStar_distance C (256*d) d (by omega) hstar x hx hne
  obtain ⟨hfA,hfB,hfAd,hfBd⟩ := four_fullSupport_of_distance CA CB hd hdist
  obtain ⟨W⟩ := localRows_nonempty CA CB hfA hfB hfAd hfBd
  exact ⟨⟨hd, CA, CB, ha, hb, he, W⟩⟩

theorem Witness.dual_dimension_A {d : ℕ} (W : Witness d) :
    Module.finrank F2 (binaryDual W.CA) = 768*d := by
  rw [binaryDual_finrank, Fintype.card_fin, W.dimension_A]
  omega

theorem Witness.dual_dimension_B {d : ℕ} (W : Witness d) :
    Module.finrank F2 (binaryDual W.CB) = 256*d := by
  rw [binaryDual_finrank, Fintype.card_fin, W.dimension_B]
  omega

section ActualCode
variable {d : ℕ} (W : Witness d)
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (a b : Fin (1024*d) → G) (invI invJ : Fin (1024*d) ≃ Fin (1024*d))

/-- The original seed has at least a quarter of its original data dimension. -/
theorem Witness.seed_encodedQubits_bounds :
    Fintype.card G * (512*d)^2 ≤
      (TannerSeed.code a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B).encodedQubits ∧
    (TannerSeed.code a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B).encodedQubits ≤
      Fintype.card G * (1024*d)^2 := by
  constructor
  · have h := TannerSeed.encodedQubits_lower a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    simp only [Fintype.card_fin, W.dimension_A, W.dimension_B,
      W.dual_dimension_A, W.dual_dimension_B] at h
    have he : (1024*d)*(1024*d) -
        (2*(256*d)*(768*d)+2*(768*d)*(256*d)) = (512*d)^2 := by
      have hx : (1024*d)*(1024*d) =
          (2*(256*d)*(768*d)+2*(768*d)*(256*d)) + (512*d)^2 := by ring
      omega
    rwa [he] at h
  · have h := (TannerSeed.code a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B).encodedQubits_le
    simpa only [TannerSeed.face_card, Fintype.card_fin, pow_two, mul_assoc] using h

/-- The true physical encoded dimension is the same positive-rate dimension. -/
theorem Witness.physical_encodedQubits_bounds (L : ℕ) (hodd : L%2=1) :
    Fintype.card G * (512*d)^2 ≤
      (TannerSubdivision.subdividedCode a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B L hodd).encodedQubits ∧
    (TannerSubdivision.subdividedCode a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B L hodd).encodedQubits ≤
      Fintype.card G * (1024*d)^2 := by
  rw [TannerSubdivision.subdivided_encodedQubits_eq_seed]
  exact W.seed_encodedQubits_bounds a b invI invJ

/-- A genuine physical logical sector exists for every actual group instance. -/
theorem Witness.physical_hasLogical (L : ℕ) (hodd : L%2=1) :
    (TannerSubdivision.subdividedCode a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B L hodd).HasLogical := by
  apply BinaryStabilizer.hasLogical_of_encodedQubits_pos
  have hp : 0 < Fintype.card G * (512*d)^2 := by
    have hd : 0 < d := by have := W.positive; omega
    exact Nat.mul_pos Fintype.card_pos (by positivity)
  exact hp.trans_le (W.physical_encodedQubits_bounds a b invI invJ L hodd).1

end ActualCode
end FractionalDimension.KPConstructionRows
