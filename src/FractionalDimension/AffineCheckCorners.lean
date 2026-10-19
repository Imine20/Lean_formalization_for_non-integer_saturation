import FractionalDimension.AffineCarrierIncidence
import FractionalDimension.SubdivisionNormalForms

/-!
# Every affine interior cell corner has a genuine neighboring source check

The four actual unit neighbors of a strict mixed-parity source grid point
cover the four native corners of its affine data cell. Boundary or old-qubit
coverage is not assumed or claimed by this interior arithmetic statement.
-/
namespace FractionalDimension.TannerPlacement
open CarrierGeometry Subdivision

set_option maxHeartbeats 600000 in
/-- The four concrete source unit steps cover all native affine corners. -/
theorem affine_corner_four_steps (side : Side) (L u v X Y : ℕ)
    (hu0 : 0 < u) (huL : u < L) (hv0 : 0 < v) (hvL : v < L)
    (hmix : (u + v) % 2 = 1)
    (hc : (affine side L u v).1 / 2 ≤ X ∧ X ≤ (affine side L u v).1 / 2 + 1 ∧
      (affine side L u v).2 / 2 ≤ Y ∧ Y ≤ (affine side L u v).2 / 2 + 1) :
    affine side L (u - 1) v = (2 * X, 2 * Y) ∨
    affine side L (u + 1) v = (2 * X, 2 * Y) ∨
    affine side L u (v - 1) = (2 * X, 2 * Y) ∨
    affine side L u (v + 1) = (2 * X, 2 * Y) := by
  have hx : X = (affine side L u v).1 / 2 ∨ X = (affine side L u v).1 / 2 + 1 := by omega
  have hy : Y = (affine side L u v).2 / 2 ∨ Y = (affine side L u v).2 / 2 + 1 := by omega
  cases side with
  | bottom =>
    by_cases huv : v ≤ u
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
  | left =>
    by_cases huv : v ≤ u
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
  | top =>
    by_cases huv : v ≤ u
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
  | right =>
    by_cases huv : v ≤ u
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · right; right; right
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega
      · right; right; left
        apply Prod.ext <;> simp only [affine, coordinateGap] at hx hy ⊢ <;> omega

/-- Every native corner of a strict face-interior data cell is the affine image
of an actual source-grid unit neighbor. No chart or incidence input is needed. -/
theorem affine_corner_has_neighbor (side : Side) (L : ℕ) (p : Grid L)
    (hp : StrictInterior p) (hmix : (p.1.val + p.2.val) % 2 = 1)
    (X Y : ℕ) (hc : CornerOf (affineDataCell side L () p hmix) X Y) :
    ∃ q : Grid L, gridAdj p q ∧ affine side L q.1.val q.2.val = (2 * X, 2 * Y) := by
  have hcorner : (affine side L p.1.val p.2.val).1 / 2 ≤ X ∧
      X ≤ (affine side L p.1.val p.2.val).1 / 2 + 1 ∧
      (affine side L p.1.val p.2.val).2 / 2 ≤ Y ∧
      Y ≤ (affine side L p.1.val p.2.val).2 / 2 + 1 := hc
  rcases hp with ⟨hu0, huL, hv0, hvL⟩
  rcases affine_corner_four_steps side L p.1.val p.2.val X Y
    hu0 huL hv0 hvL hmix hcorner with h | h | h | h
  · refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_, h⟩
    left
    refine ⟨Or.inr ?_, rfl⟩
    change p.1.val - 1 + 1 = p.1.val
    omega
  · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_, h⟩
    exact Or.inl ⟨Or.inl rfl, rfl⟩
  · refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ?_, h⟩
    right
    refine ⟨rfl, Or.inr ?_⟩
    change p.2.val - 1 + 1 = p.2.val
    omega
  · refine ⟨(p.1, ⟨p.2.val + 1, by omega⟩), ?_, h⟩
    exact Or.inr ⟨rfl, Or.inl rfl⟩


/-- The source witness is a genuine X- or Z-colored neighboring check. -/
theorem affine_corner_has_check_neighbor (side : Side) (L : ℕ) (p : Grid L)
    (hp : StrictInterior p) (hmix : (p.1.val + p.2.val) % 2 = 1)
    (X Y : ℕ) (hc : CornerOf (affineDataCell side L () p hmix) X Y) :
    ∃ q : Grid L, gridAdj p q ∧
      (gridLevel q.1.val q.2.val = 0 ∨ gridLevel q.1.val q.2.val = 2) ∧
      affine side L q.1.val q.2.val = (2 * X, 2 * Y) := by
  obtain ⟨q, hpq, hq⟩ := affine_corner_has_neighbor side L p hp hmix X Y hc
  refine ⟨q, hpq, ?_, hq⟩
  have heven := gridAdj_other_parity p q hmix hpq
  unfold gridLevel
  split_ifs <;> omega

end FractionalDimension.TannerPlacement
