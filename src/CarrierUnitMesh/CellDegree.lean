import FractionalDimension.CarrierGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The literal manuscript constant for the ACTUAL common-corner cell graph.
Four corners, at most b^2 compatible original sheets per corner, and at most
four cells on a fixed sheet at that corner give degree at most 16*b^2.
No degree, metric, cardinality, or connectivity certificate is an input. -/
namespace FractionalDimension.CarrierGeometry
noncomputable section

private def cornerCells {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) : Finset (Cell H js.prod) := by
  classical
  exact Finset.univ.filter (fun d => CornerOf d X Y ∧ SheetCompatible js e g d.sheet X Y)

private theorem cornerCells_card_le {H : Type*} [Fintype H] {b : ℕ} (hb : 1 ≤ b)
    (js : List ℕ) (e : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) :
    (cornerCells js e g X Y).card ≤ 4 * b ^ 2 := by
  classical
  let f (d : Cell H js.prod) : H × ℕ × ℕ := (d.sheet, d.x.val, d.y.val)
  let t : Finset (H × ℕ × ℕ) :=
    (compatibleSheets js e g X Y).product
      (({X - 1, X} : Finset ℕ).product ({Y - 1, Y} : Finset ℕ))
  have hmap : Set.MapsTo f (cornerCells js e g X Y) t := by
    intro d hd
    have h := (Finset.mem_filter.mp hd).2
    rcases h with ⟨hc, hs⟩
    rcases hc with ⟨hx0, hx1, hy0, hy1⟩
    change (d.sheet, d.x.val, d.y.val) ∈ t
    simp only [t, Finset.product_eq_sprod, Finset.mem_product]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hinj : (cornerCells js e g X Y : Set (Cell H js.prod)).InjOn f := by
    intro d hd k hk heq
    have hs : d.sheet = k.sheet := congrArg Prod.fst heq
    have hx : d.x.val = k.x.val := congrArg (fun t : H × ℕ × ℕ => t.2.1) heq
    have hy : d.y.val = k.y.val := congrArg (fun t : H × ℕ × ℕ => t.2.2) heq
    exact Cell.ext hs (Fin.ext hx) (Fin.ext hy)
  calc
    (cornerCells js e g X Y).card ≤ t.card := Finset.card_le_card_of_injOn f hmap hinj
    _ = (compatibleSheets js e g X Y).card *
        (({X - 1, X} : Finset ℕ).card * ({Y - 1, Y} : Finset ℕ).card) := by
      simp only [t, Finset.product_eq_sprod, Finset.card_product]
    _ ≤ b ^ 2 * (2 * 2) := Nat.mul_le_mul
      (compatibleSheets_card_le hb js e g X Y)
      (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two)
    _ = 4 * b ^ 2 := by ring

/-- All actual cell neighbors, with finiteness derived from the supplied genuine
sheet encoding; no additional Fintype or Nonempty hypothesis is required. -/
def cellNeighbors {H : Type*} {b : ℕ} (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) : Finset (Cell H js.prod) := by
  classical
  letI : Fintype H := Fintype.ofEquiv (DigitWord b js.length) e.symm
  exact Finset.univ.filter (fun d => (cellGraph js e).Adj c d)

@[simp] theorem mem_cellNeighbors {H : Type*} {b : ℕ} (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (c d : Cell H js.prod) :
    d ∈ cellNeighbors js e c ↔ (cellGraph js e).Adj c d := by
  classical
  simp [cellNeighbors]

/-- The exact numerical estimate stated for J in the manuscript. -/
theorem cellNeighbors_card_le_sixteen_mul_sq {H : Type*} {b : ℕ} (hb : 1 ≤ b)
    (js : List ℕ) (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    (cellNeighbors js e c).card ≤ 16 * b ^ 2 := by
  classical
  letI : Fintype H := Fintype.ofEquiv (DigitWord b js.length) e.symm
  let Xs : Finset ℕ := {c.x.val, c.x.val + 1}
  let Ys : Finset ℕ := {c.y.val, c.y.val + 1}
  let A := Xs.biUnion (fun X => Ys.biUnion (fun Y => cornerCells js e c.sheet X Y))
  have hsub : cellNeighbors js e c ⊆ A := by
    intro d hd
    obtain ⟨hne, X, Y, hc, hdc, hs⟩ := (mem_cellNeighbors js e c d).mp hd
    have hX : X ∈ Xs := by
      simp only [Xs, Finset.mem_insert, Finset.mem_singleton]
      dsimp [CornerOf] at hc
      omega
    have hY : Y ∈ Ys := by
      simp only [Ys, Finset.mem_insert, Finset.mem_singleton]
      dsimp [CornerOf] at hc
      omega
    exact Finset.mem_biUnion.mpr ⟨X, hX,
      Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc, hs⟩⟩⟩
  have hY (X : ℕ) :
      (Ys.biUnion (fun Y => cornerCells js e c.sheet X Y)).card ≤ 8 * b ^ 2 := by
    calc
      _ ≤ Ys.card * (4 * b ^ 2) := Finset.card_biUnion_le_card_mul Ys
        (fun Y => cornerCells js e c.sheet X Y) (4 * b ^ 2)
        (fun Y _ => cornerCells_card_le hb js e c.sheet X Y)
      _ ≤ 2 * (4 * b ^ 2) := Nat.mul_le_mul_right _ Finset.card_le_two
      _ = 8 * b ^ 2 := by ring
  calc
    (cellNeighbors js e c).card ≤ A.card := Finset.card_le_card hsub
    _ ≤ Xs.card * (8 * b ^ 2) := Finset.card_biUnion_le_card_mul Xs
      (fun X => Ys.biUnion (fun Y => cornerCells js e c.sheet X Y)) (8 * b ^ 2)
      (fun X _ => hY X)
    _ ≤ 2 * (8 * b ^ 2) := Nat.mul_le_mul_right _ Finset.card_le_two
    _ = 16 * b ^ 2 := by ring

/-- Equality to the conventional SimpleGraph degree under any actual finite
sheet instance; it states that the preceding count is precisely the degree. -/
theorem cellNeighbors_card_eq_degree {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    [DecidableRel (cellGraph js e).Adj] :
    (cellNeighbors js e c).card = (cellGraph js e).degree c := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext d
  simp

end
end FractionalDimension.CarrierGeometry
