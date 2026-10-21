import CarrierUnitMesh.FiberCounts
import FractionalDimension.CliqueBlowupSpheres

set_option backward.isDefEq.respectTransparency false

/-! Genuine finite closed balls in the original cell graph and literal refined
unit graph. All finiteness is derived internally from the actual encoding.
This source is a candidate pending native verification. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} {b : ℕ} {js : List ℕ}

/-- A finite enumeration of the ACTUAL sheets, derived from their encoding. -/
def encodedSheetFintype (e : H ≃ DigitWord b js.length) : Fintype H :=
  Fintype.ofEquiv (DigitWord b js.length) e.symm

/-- Surjectivity of the actual quotient map gives finite refined vertices. -/
def refinedVertexFintype (e : H ≃ DigitWord b js.length) :
    Fintype (RefinedVertex js e) := by
  classical
  letI : Fintype H := encodedSheetFintype e
  exact Fintype.ofSurjective (Quotient.mk (refinedSetoid js e)) (by
    intro v
    refine Quotient.inductionOn v ?_
    intro p
    exact ⟨p,rfl⟩)

/-- A genuine vertex already supplies a sheet; no nonemptiness premise is added. -/
theorem sheet_nonempty_of_refined_vertex (e : H ≃ DigitWord b js.length)
    (v : RefinedVertex js e) : Nonempty H := by
  refine Quotient.inductionOn v ?_
  rintro ⟨g,X,Y⟩
  exact ⟨g⟩

/-- The accepted closed-ball definition, on the ORIGINAL cell graph. -/
def cellBall (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (r : ℕ) : Finset (Cell H S.length) := by
  letI : Fintype H := encodedSheetFintype e
  exact CliqueBlowupSpheres.ball (cellGraph S.ratios e) c r

/-- The same accepted closed-ball definition, on the LITERAL unit mesh. -/
def refinedBall (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (v : RefinedVertex S.ratios e) (r : ℕ) : Finset (RefinedVertex S.ratios e) := by
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  exact CliqueBlowupSpheres.ball (refinedUnitGraph S.ratios e) v r

@[simp] theorem mem_cellBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (r : ℕ) :
    d ∈ cellBall S e c r ↔ (cellGraph S.ratios e).dist c d ≤ r := by
  letI : Fintype H := encodedSheetFintype e
  exact CliqueBlowupSpheres.mem_ball (cellGraph S.ratios e) c d r

@[simp] theorem mem_refinedBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v w : RefinedVertex S.ratios e) (r : ℕ) :
    w ∈ refinedBall S e v r ↔ (refinedUnitGraph S.ratios e).dist v w ≤ r := by
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  exact CliqueBlowupSpheres.mem_ball (refinedUnitGraph S.ratios e) v w r

theorem refinedBall_card_pos (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    1 ≤ (refinedBall S e v r).card := by
  apply Finset.one_le_card.mpr
  refine ⟨v,(mem_refinedBall S e v v r).mpr ?_⟩
  simp only [SimpleGraph.dist_self]
  exact Nat.zero_le r

/-- At radius zero, true derived cell connectedness rules out phantom points. -/
theorem cellBall_zero (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length) :
    cellBall S e c 0 = {c} := by
  classical
  letI : Nonempty H := ⟨c.sheet⟩
  ext d
  rw [mem_cellBall,Finset.mem_singleton]
  constructor
  · intro hd
    exact ((cellGraph_connected S e).dist_eq_zero_iff.mp (by omega)).symm
  · intro hd
    subst d
    simp only [SimpleGraph.dist_self,le_refl]

/-- Projection places each actual fine ball in a union of true fibers over
its original cell ball; no metric or multiplicity certificate is supplied. -/
theorem refinedBall_subset_fibers (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    refinedBall S e v r ⊆
      (cellBall S e (incidentCell S e v) r).biUnion (incidentFiber S e) := by
  classical
  letI : Nonempty H := sheet_nonempty_of_refined_vertex e v
  intro w hw
  apply Finset.mem_biUnion.mpr
  refine ⟨incidentCell S e w,?_,(mem_incidentFiber_iff S e _ w).mpr rfl⟩
  apply (mem_cellBall S e _ _ r).mpr
  exact (incidentCell_distance_le S e v w).trans ((mem_refinedBall S e v w r).mp hw)

/-- Upper comparison for EVERY natural radius, including zero. -/
theorem refinedBall_card_le_nine_cellBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (refinedBall S e v r).card ≤ 9 * (cellBall S e (incidentCell S e v) r).card := by
  classical
  let T := cellBall S e (incidentCell S e v) r
  calc
    _ ≤ (T.biUnion (incidentFiber S e)).card :=
      Finset.card_le_card (refinedBall_subset_fibers S e v r)
    _ ≤ ∑ c ∈ T, (incidentFiber S e c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ T, 9 := Finset.sum_le_sum (fun c _ => card_incidentFiber_le_nine S e c)
    _ = 9 * T.card := by simp [Nat.mul_comm]

/-- For r>=2, centers of the small original ball genuinely lie in the fine ball.
This geometric inclusion is NOT asserted at microscopic radii0or1. -/
theorem centers_small_cellBall_subset (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e)
    (r : ℕ) (hr : 2 ≤ r) :
    (cellBall S e (incidentCell S e v) ((r-2)/4)).image (center e) ⊆
      refinedBall S e v r := by
  classical
  letI : Nonempty H := sheet_nonempty_of_refined_vertex e v
  intro w hw
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
  apply (mem_refinedBall S e v (center e c) r).mpr
  have ha := fine_incident_distance_to_center_le_two e (incidentCell_spec S e v)
  have hb := center_distance_le_four S e (incidentCell S e v) c
  have hc' := (mem_cellBall S e (incidentCell S e v) c ((r-2)/4)).mp hc
  have ht := (refined_connected S e).dist_triangle
    (u := v) (v := center e (incidentCell S e v)) (w := center e c)
  omega

/-- The center injection gives the lower cardinality comparison at r>=2. -/
theorem cellBall_card_le_refinedBall_of_two_le (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e)
    (r : ℕ) (hr : 2 ≤ r) :
    (cellBall S e (incidentCell S e v) ((r-2)/4)).card ≤ (refinedBall S e v r).card := by
  classical
  calc
    _ = ((cellBall S e (incidentCell S e v) ((r-2)/4)).image (center e)).card :=
      (Finset.card_image_of_injective _ (center_injective e)).symm
    _ ≤ _ := Finset.card_le_card (centers_small_cellBall_subset S e v r hr)

/-- At r0or1 the small original ball has one point, and the fine root itself
provides the lower bound. Thus the cardinality statement holds at ALLradii. -/
theorem cellBall_card_le_refinedBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (cellBall S e (incidentCell S e v) ((r-2)/4)).card ≤ (refinedBall S e v r).card := by
  classical
  by_cases hr : 2 ≤ r
  · exact cellBall_card_le_refinedBall_of_two_le S e v r hr
  · have hsmall : (r-2)/4=0 := by omega
    rw [hsmall,cellBall_zero S e,Finset.card_singleton]
    exact refinedBall_card_pos S e v r

/-- Exact all-natural-radius ball-card comparison for the literal carrier. -/
theorem refined_cell_ball_card_comparison (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (cellBall S e (incidentCell S e v) ((r-2)/4)).card ≤ (refinedBall S e v r).card ∧
      (refinedBall S e v r).card ≤ 9 * (cellBall S e (incidentCell S e v) r).card :=
  ⟨cellBall_card_le_refinedBall S e v r,refinedBall_card_le_nine_cellBall S e v r⟩

end
end FractionalDimension.CarrierUnitMesh
