import FractionalDimension.AffineCheckCorners
import FractionalDimension.TannerFaceConsistency

/-!
# All native corners along actual affine spokes and original qubits

The opposite check color selects the missing affine half at a boundary. The
witnesses remain actual source-grid unit neighbors. These purely arithmetic
statements make no seed existence or face-multiplicity assumption.
-/
namespace FractionalDimension.TannerPlacement
open CarrierGeometry Subdivision

/-- Both opposite Z colors together cover all four native corners along an
actual strict X incidence spoke. -/
theorem xSpoke_corner_has_neighbor (x : Bool) (L : ℕ) (t : Fin (L + 1))
    (ht0 : 0 < t.val) (htL : t.val < L) (htodd : t.val % 2 = 1) (X Y : ℕ)
    (hc : (xSpokeCoordinates x L t.val).1 / 2 ≤ X ∧
      X ≤ (xSpokeCoordinates x L t.val).1 / 2 + 1 ∧
      (xSpokeCoordinates x L t.val).2 / 2 ≤ Y ∧
      Y ≤ (xSpokeCoordinates x L t.val).2 / 2 + 1) :
    ∃ z : Bool, ∃ q : Grid L, gridAdj (t, 0) q ∧
      affine (sideOfChecks x z) L q.1.val q.2.val = (2 * X, 2 * Y) := by
  have hx : X = (xSpokeCoordinates x L t.val).1 / 2 ∨
      X = (xSpokeCoordinates x L t.val).1 / 2 + 1 := by omega
  have hy : Y = (xSpokeCoordinates x L t.val).2 / 2 ∨
      Y = (xSpokeCoordinates x L t.val).2 / 2 + 1 := by omega
  cases x with
  | false =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨false, (⟨t.val - 1, by omega⟩, 0), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change t.val - 1 + 1 = t.val
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨true, (t, ⟨1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨false, (t, ⟨1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨false, (⟨t.val + 1, by omega⟩, 0), ?_, ?_⟩
      · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
  | true =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨true, (⟨t.val + 1, by omega⟩, 0), ?_, ?_⟩
      · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨true, (t, ⟨1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨false, (t, ⟨1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega
    · refine ⟨true, (⟨t.val - 1, by omega⟩, 0), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change t.val - 1 + 1 = t.val
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, xSpokeCoordinates, coordinateGap] at hx hy ⊢ <;> omega

/-- Both opposite X colors cover every native corner of a strict Z spoke.
The source parameter is oriented from its original Z endpoint. -/
theorem zSpoke_corner_has_neighbor (z : Bool) (L : ℕ) (t : Fin (L + 1))
    (ht0 : 0 < t.val) (htL : t.val < L) (htodd : t.val % 2 = 1) (X Y : ℕ)
    (hc : (zSpokeCoordinates z L t.val).1 / 2 ≤ X ∧
      X ≤ (zSpokeCoordinates z L t.val).1 / 2 + 1 ∧
      (zSpokeCoordinates z L t.val).2 / 2 ≤ Y ∧
      Y ≤ (zSpokeCoordinates z L t.val).2 / 2 + 1) :
    ∃ x : Bool, ∃ q : Grid L, gridAdj (Fin.last L, Fin.rev t) q ∧
      affine (sideOfChecks x z) L q.1.val q.2.val = (2 * X, 2 * Y) := by
  have ht : t.val ≤ L := by omega
  have hx : X = (zSpokeCoordinates z L t.val).1 / 2 ∨
      X = (zSpokeCoordinates z L t.val).1 / 2 + 1 := by omega
  have hy : Y = (zSpokeCoordinates z L t.val).2 / 2 ∨
      Y = (zSpokeCoordinates z L t.val).2 / 2 + 1 := by omega
  have hrv : (Fin.rev t).val = L - t.val := by simp only [Fin.val_rev]; omega
  cases z with
  | false =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨false, (⟨L - 1, by omega⟩, Fin.rev t), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change L - 1 + 1 = L
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨false, (Fin.last L, ⟨(Fin.rev t).val - 1, by omega⟩), ?_, ?_⟩
      · right
        refine ⟨rfl, Or.inr ?_⟩
        change (Fin.rev t).val - 1 + 1 = (Fin.rev t).val
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨false, (Fin.last L, ⟨(Fin.rev t).val + 1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨true, (⟨L - 1, by omega⟩, Fin.rev t), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change L - 1 + 1 = L
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
  | true =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine ⟨false, (⟨L - 1, by omega⟩, Fin.rev t), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change L - 1 + 1 = L
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨false, (Fin.last L, ⟨(Fin.rev t).val + 1, by omega⟩), ?_, ?_⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨false, (Fin.last L, ⟨(Fin.rev t).val - 1, by omega⟩), ?_, ?_⟩
      · right
        refine ⟨rfl, Or.inr ?_⟩
        change (Fin.rev t).val - 1 + 1 = (Fin.rev t).val
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega
    · refine ⟨true, (⟨L - 1, by omega⟩, Fin.rev t), ?_, ?_⟩
      · left
        refine ⟨Or.inr ?_, rfl⟩
        change L - 1 + 1 = L
        omega
      · apply Prod.ext <;>
        simp [sideOfChecks, affine, zSpokeCoordinates, coordinateGap, Fin.val_rev] at hx hy ⊢ <;> omega

/-- Original qubit corners are covered by the four genuine check-color pairs,
including the smallest odd subdivision L=1. -/
theorem oldQ_corner_has_neighbor (L : ℕ) (hodd : L % 2 = 1) (X Y : ℕ)
    (hc : L / 2 ≤ X ∧ X ≤ L / 2 + 1 ∧ L / 2 ≤ Y ∧ Y ≤ L / 2 + 1) :
    ∃ x z : Bool, ∃ q : Grid L, gridAdj (Fin.last L, 0) q ∧
      affine (sideOfChecks x z) L q.1.val q.2.val = (2 * X, 2 * Y) := by
  have hL : 0 < L := by omega
  have hx : X = L / 2 ∨ X = L / 2 + 1 := by omega
  have hy : Y = L / 2 ∨ Y = L / 2 + 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · refine ⟨false, false, (⟨L - 1, by omega⟩, 0), ?_, ?_⟩
    · left
      refine ⟨Or.inr ?_, rfl⟩
      change L - 1 + 1 = L
      omega
    · apply Prod.ext <;>
      simp [sideOfChecks, affine, coordinateGap] at hx hy ⊢ <;> omega
  · refine ⟨false, true, (Fin.last L, ⟨1, by omega⟩), ?_, ?_⟩
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · apply Prod.ext <;>
      simp [sideOfChecks, affine, coordinateGap] at hx hy ⊢ <;> omega
  · refine ⟨false, false, (Fin.last L, ⟨1, by omega⟩), ?_, ?_⟩
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · apply Prod.ext <;>
      simp [sideOfChecks, affine, coordinateGap] at hx hy ⊢ <;> omega
  · refine ⟨true, true, (⟨L - 1, by omega⟩, 0), ?_, ?_⟩
    · left
      refine ⟨Or.inr ?_, rfl⟩
      change L - 1 + 1 = L
      omega
    · apply Prod.ext <;>
      simp [sideOfChecks, affine, coordinateGap] at hx hy ⊢ <;> omega

end FractionalDimension.TannerPlacement
