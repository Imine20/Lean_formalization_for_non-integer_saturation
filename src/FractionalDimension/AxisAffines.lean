import FractionalDimension.ExtremaCandidates
import FractionalDimension.SphereCounting

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

/-- The four possible nonzero affine slopes after canonical contraction.
The three possible exterior-hold totals are added separately. -/
def axisAffineBase (s u v : ℕ) : Finset (ℤ × ℤ) :=
  {(-1, 2*(v:ℤ)-(s:ℤ)), (1, 2*((v:ℤ)-(u:ℤ))-(s:ℤ)),
    (-1, 2*((v:ℤ)-(u:ℤ))+(s:ℤ)), (1, (s:ℤ)-2*(u:ℤ))}

noncomputable def axisAffineCandidates (s : ℕ) (walls : Finset ℕ) : Finset (ℤ × ℤ) :=
  (axisAffineBase s (lowerAnchor s walls) (upperAnchor s walls)).biUnion
    (fun a => (Finset.range 3).image (fun h : ℕ => (a.1, a.2+(h:ℤ))))

theorem axisAffineBase_card (s u v : ℕ) : (axisAffineBase s u v).card ≤ 4 := by
  unfold axisAffineBase
  have h1 := Finset.card_insert_le (-1, 2*(v:ℤ)-(s:ℤ))
    ({(1, 2*((v:ℤ)-(u:ℤ))-(s:ℤ)), (-1, 2*((v:ℤ)-(u:ℤ))+(s:ℤ)), (1, (s:ℤ)-2*(u:ℤ))} : Finset (ℤ×ℤ))
  have h2 := Finset.card_insert_le (1, 2*((v:ℤ)-(u:ℤ))-(s:ℤ))
    ({(-1, 2*((v:ℤ)-(u:ℤ))+(s:ℤ)), (1, (s:ℤ)-2*(u:ℤ))} : Finset (ℤ×ℤ))
  have h3 := Finset.card_insert_le (-1, 2*((v:ℤ)-(u:ℤ))+(s:ℤ))
    ({(1, (s:ℤ)-2*(u:ℤ))} : Finset (ℤ×ℤ))
  simp only [Finset.card_singleton] at h3
  omega

theorem axisAffineCandidates_card (s : ℕ) (walls : Finset ℕ) :
    (axisAffineCandidates s walls).card ≤ 12 := by
  classical
  calc
    _ ≤ ∑ a ∈ axisAffineBase s (lowerAnchor s walls) (upperAnchor s walls),
        ((Finset.range 3).image (fun h : ℕ => (a.1, a.2+(h:ℤ)))).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ axisAffineBase s (lowerAnchor s walls) (upperAnchor s walls), 3 := by
      apply Finset.sum_le_sum
      intro a ha
      exact (Finset.card_image_le).trans (by simp)
    _ = (axisAffineBase s (lowerAnchor s walls) (upperAnchor s walls)).card * 3 := by simp
    _ ≤ 12 := by have := axisAffineBase_card s (lowerAnchor s walls) (upperAnchor s walls); omega

theorem axisAffineCandidates_nonzero (s : ℕ) (walls : Finset ℕ) (a : ℤ × ℤ)
    (ha : a ∈ axisAffineCandidates s walls) : a.1 ≠ 0 := by
  obtain ⟨base, hbase, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
  simp only [axisAffineBase, Finset.mem_insert, Finset.mem_singleton] at hbase
  rcases hbase with rfl | rfl | rfl | rfl <;> norm_num

/-- Every contracted axis length has one of twelve fixed nonzero affine
formulas. The candidate set depends on the root and assigned walls, never
the moving endpoint. Endpoints on partition lines are included. -/
theorem AxisPlan.contract_affine {L s x : ℕ} (A : AxisPlan L s x) :
    ∃ a ∈ axisAffineCandidates s A.walls,
      a.1 * (x:ℤ) + a.2 = (A.contract.length : ℤ) := by
  classical
  let u := lowerAnchor s A.walls
  let v := upperAnchor s A.walls
  let hm : ℕ := if A.contract.a ∈ A.walls then 1 else 0
  let hp : ℕ := if A.contract.b+1 ∈ A.walls then 1 else 0
  have hm1 : hm ≤ 1 := by dsimp [hm]; split_ifs <;> omega
  have hp1 : hp ≤ 1 := by dsimp [hp]; split_ifs <;> omega
  have hu : u ≤ s := lowerAnchor_le_start s A.walls
  have hv : s ≤ v := start_le_upperAnchor s A.walls
  have hlength : A.contract.length =
      axisLength (min u x) (max v x) s x hm hp := rfl
  have hmem (base : ℤ×ℤ) (hb : base ∈ axisAffineBase s u v) :
      (base.1, base.2 + ((hm+hp:ℕ):ℤ)) ∈ axisAffineCandidates s A.walls := by
    apply Finset.mem_biUnion.mpr
    refine ⟨base, hb, Finset.mem_image.mpr ⟨hm+hp, ?_, rfl⟩⟩
    exact Finset.mem_range.mpr (by omega)
  by_cases hxu : x ≤ u
  · let base : ℤ×ℤ := (-1, 2*(v:ℤ)-(s:ℤ))
    refine ⟨_, hmem base (by simp [base, axisAffineBase]), ?_⟩
    rw [hlength]
    simp only [base, min_eq_right hxu, max_eq_left (by omega : x ≤ v), axisLength, coordinateGap]
    omega
  by_cases hvx : v ≤ x
  · let base : ℤ×ℤ := (1, (s:ℤ)-2*(u:ℤ))
    refine ⟨_, hmem base (by simp [base, axisAffineBase]), ?_⟩
    rw [hlength]
    simp only [base, min_eq_left (by omega : u ≤ x), max_eq_right hvx, axisLength, coordinateGap]
    omega
  by_cases hxs : x ≤ s
  · let base : ℤ×ℤ := (1, 2*((v:ℤ)-(u:ℤ))-(s:ℤ))
    refine ⟨_, hmem base (by simp [base, axisAffineBase]), ?_⟩
    rw [hlength]
    simp only [base, min_eq_left (by omega : u ≤ x), max_eq_left (by omega : x ≤ v), axisLength, coordinateGap]
    omega
  · let base : ℤ×ℤ := (-1, 2*((v:ℤ)-(u:ℤ))+(s:ℤ))
    refine ⟨_, hmem base (by simp [base, axisAffineBase]), ?_⟩
    rw [hlength]
    simp only [base, min_eq_left (by omega : u ≤ x), max_eq_left (by omega : x ≤ v), axisLength, coordinateGap]
    omega

end FractionalDimension.CarrierGeometry
