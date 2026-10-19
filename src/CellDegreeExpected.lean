import CarrierUnitMesh.CellDegree

open FractionalDimension.CarrierGeometry

example {H : Type*} {b : ℕ} (hb : 1 ≤ b) (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    (cellNeighbors js e c).card ≤ 16 * b ^ 2 :=
  cellNeighbors_card_le_sixteen_mul_sq hb js e c

example {H : Type*} [Fintype H] {b : ℕ} (hb : 1 ≤ b) (js : List ℕ)
    (e : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    [DecidableRel (cellGraph js e).Adj] :
    (cellGraph js e).degree c ≤ 16 * b ^ 2 := by
  rw [← cellNeighbors_card_eq_degree js e c]
  exact cellNeighbors_card_le_sixteen_mul_sq hb js e c

#print axioms FractionalDimension.CarrierGeometry.mem_cellNeighbors
#print axioms FractionalDimension.CarrierGeometry.cellNeighbors_card_le_sixteen_mul_sq
#print axioms FractionalDimension.CarrierGeometry.cellNeighbors_card_eq_degree
