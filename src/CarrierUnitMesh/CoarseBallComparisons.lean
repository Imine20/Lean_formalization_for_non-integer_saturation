import CarrierUnitMesh.CoarseFiberCounts

/-! Source-only candidate: actual coarse/fine balls and the parity retraction.
No compilation or formal acceptance is claimed for this new leaf.
All finiteness is derived from e. Microscopic lower bounds use cardinality,
not a false assertion that the even representative lies in every radius-one ball. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} {b : ℕ} {js : List ℕ}

/-- Each actual fine point has a genuine walk of length at most two to its even floor representative. -/
theorem fine_to_double_floor_walk (e : H ≃ DigitWord b js.length) (v : RefinedVertex js e) :
    ∃ p : (refinedUnitGraph js e).Walk v (doubleVertex e (floorVertex e v)), p.length ≤ 2 := by
  refine Quotient.inductionOn v ?_
  rintro ⟨g,X,Y⟩
  let AX := twiceFin (floorFin X)
  let AY := twiceFin (floorFin Y)
  change ∃ p : (refinedUnitGraph js e).Walk (refinedMk e g X Y)
    (refinedMk e g AX AY), p.length ≤ 2
  have hx : refinedMk e g X Y=refinedMk e g AX Y ∨
      (refinedUnitGraph js e).Adj (refinedMk e g X Y) (refinedMk e g AX Y) := by
    by_cases he : X=AX
    · exact Or.inl (by rw [he])
    · apply Or.inr
      apply same_sheet_unit_adj
      apply Or.inl
      refine ⟨?_,rfl⟩
      have hn : X.val ≠ 2*(X.val/2) := by
        intro hh
        apply he
        apply Fin.ext
        simpa only [AX,twiceFin,floorFin] using hh
      dsimp [AX,twiceFin,floorFin]
      omega
  have hy : refinedMk e g AX Y=refinedMk e g AX AY ∨
      (refinedUnitGraph js e).Adj (refinedMk e g AX Y) (refinedMk e g AX AY) := by
    by_cases he : Y=AY
    · exact Or.inl (by rw [he])
    · apply Or.inr
      apply same_sheet_unit_adj
      apply Or.inr
      refine ⟨rfl,?_⟩
      have hn : Y.val ≠ 2*(Y.val/2) := by
        intro hh
        apply he
        apply Fin.ext
        simpa only [AY,twiceFin,floorFin] using hh
      dsimp [AY,twiceFin,floorFin]
      omega
  obtain ⟨px,hpx⟩ := walk_le_one_of_eq_or_adj hx
  obtain ⟨py,hpy⟩ := walk_le_one_of_eq_or_adj hy
  refine ⟨px.append py,?_⟩
  simp only [SimpleGraph.Walk.length_append]
  omega

theorem fine_distance_to_double_floor_le_two (e : H ≃ DigitWord b js.length)
    (v : RefinedVertex js e) :
    (refinedUnitGraph js e).dist v (doubleVertex e (floorVertex e v)) ≤ 2 := by
  obtain ⟨p,hp⟩ := fine_to_double_floor_walk e v
  exact (SimpleGraph.dist_le p).trans hp

/-- An actual distance comparison for all fine roots; connectedness comes from constructed walks. -/
theorem fine_floor_distance_comparison (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v w : RefinedVertex S.ratios e) :
    (coarseUnitGraph S.ratios e).dist (floorVertex e v) (floorVertex e w) ≤
        (refinedUnitGraph S.ratios e).dist v w ∧
      (refinedUnitGraph S.ratios e).dist v w ≤
        2*(coarseUnitGraph S.ratios e).dist (floorVertex e v) (floorVertex e w)+4 := by
  letI : Nonempty H := sheet_nonempty_of_coarse_vertex e (floorVertex e v)
  refine ⟨floor_distance_le S e v w,?_⟩
  have hv := fine_distance_to_double_floor_le_two e v
  have hw : (refinedUnitGraph S.ratios e).dist (doubleVertex e (floorVertex e w)) w ≤ 2 := by
    rw [SimpleGraph.dist_comm]
    exact fine_distance_to_double_floor_le_two e w
  have hm := double_distance_le_two S e (floorVertex e v) (floorVertex e w)
  have ht1 := (refined_connected S e).dist_triangle
    (u := v) (v := doubleVertex e (floorVertex e v)) (w := w)
  have ht2 := (refined_connected S e).dist_triangle
    (u := doubleVertex e (floorVertex e v)) (v := doubleVertex e (floorVertex e w)) (w := w)
  omega

/-- The actual coarse quotient is finite because its raw domain is finite. -/
def coarseVertexFintype (e : H ≃ DigitWord b js.length) : Fintype (CarrierVertex js e) := by
  classical
  letI : Fintype H := encodedSheetFintype e
  exact Fintype.ofSurjective (Quotient.mk (carrierVertexSetoid js e)) (by
    intro u
    refine Quotient.inductionOn u ?_
    intro p
    exact ⟨p,rfl⟩)

/-- Genuine closed balls in the literal coarse unit graph, using the accepted ball definition. -/
def coarseBall (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (u : CarrierVertex S.ratios e) (r : ℕ) : Finset (CarrierVertex S.ratios e) := by
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  exact CliqueBlowupSpheres.ball (coarseUnitGraph S.ratios e) u r

@[simp] theorem mem_coarseBall (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (u w : CarrierVertex S.ratios e) (r : ℕ) :
    w ∈ coarseBall S e u r ↔ (coarseUnitGraph S.ratios e).dist u w ≤ r := by
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  exact CliqueBlowupSpheres.mem_ball (coarseUnitGraph S.ratios e) u w r

theorem coarseBall_zero (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (u : CarrierVertex S.ratios e) : coarseBall S e u 0={u} := by
  classical
  letI : Nonempty H := sheet_nonempty_of_coarse_vertex e u
  ext w
  rw [mem_coarseBall,Finset.mem_singleton]
  constructor
  · intro hw
    exact ((coarse_connected S e).dist_eq_zero_iff.mp (by omega)).symm
  · intro hw
    subst w
    simp only [SimpleGraph.dist_self,le_refl]

/-- Fine-ball projection lands in real coarse balls, with true fibers over those points. -/
theorem refinedBall_subset_floorFibers (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    refinedBall S e v r ⊆ (coarseBall S e (floorVertex e v) r).biUnion (floorFiber e) := by
  classical
  intro w hw
  apply Finset.mem_biUnion.mpr
  refine ⟨floorVertex e w,?_,(mem_floorFiber e _ w).mpr rfl⟩
  apply (mem_coarseBall S e _ _ r).mpr
  exact (floor_distance_le S e v w).trans ((mem_refinedBall S e v w r).mp hw)

/-- Every natural radius, without an extra finite-sheet or degree hypothesis. -/
theorem refinedBall_card_le_max_coarseBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (refinedBall S e v r).card ≤ 4*(max 1 b)^2*(coarseBall S e (floorVertex e v) r).card := by
  classical
  let T := coarseBall S e (floorVertex e v) r
  calc
    _ ≤ (T.biUnion (floorFiber e)).card := Finset.card_le_card (refinedBall_subset_floorFibers S e v r)
    _ ≤ ∑ u ∈ T, (floorFiber e u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T, 4*(max 1 b)^2 := Finset.sum_le_sum (fun u _ => floorFiber_card_le_max e u)
    _ = 4*(max 1 b)^2*T.card := by simp [Nat.mul_comm]

theorem refinedBall_card_le_coarseBall (hb : 1 ≤ b) (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (refinedBall S e v r).card ≤ 4*b^2*(coarseBall S e (floorVertex e v) r).card := by
  simpa only [Nat.max_eq_right hb] using refinedBall_card_le_max_coarseBall S e v r

/-- Doubled coarse points in radius floor(r/2) lie in the actual fine ball for all r. -/
theorem doubled_small_coarseBall_subset (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (u : CarrierVertex S.ratios e) (r : ℕ) :
    (coarseBall S e u (r/2)).image (doubleVertex e) ⊆ refinedBall S e (doubleVertex e u) r := by
  classical
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
  apply (mem_refinedBall S e (doubleVertex e u) (doubleVertex e a) r).mpr
  have hd := double_distance_le_two S e u a
  have ha' := (mem_coarseBall S e u a (r/2)).mp ha
  omega

theorem coarseBall_card_le_refinedBall_double (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (u : CarrierVertex S.ratios e) (r : ℕ) :
    (coarseBall S e u (r/2)).card ≤ (refinedBall S e (doubleVertex e u) r).card := by
  classical
  calc
    _ = ((coarseBall S e u (r/2)).image (doubleVertex e)).card :=
      (Finset.card_image_of_injective _ (doubleVertex_injective e)).symm
    _ ≤ _ := Finset.card_le_card (doubled_small_coarseBall_subset S e u r)

theorem coarseBall_card_le_refinedBall_twice (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (u : CarrierVertex S.ratios e) (r : ℕ) :
    (coarseBall S e u r).card ≤ (refinedBall S e (doubleVertex e u) (2*r)).card := by
  have h := coarseBall_card_le_refinedBall_double S e u (2*r)
  have hr : (2*r)/2=r := by omega
  simpa only [hr] using h

/-- For r>=2, the even representatives genuinely lie in the arbitrary-root fine ball. -/
theorem doubled_floor_small_coarseBall_subset (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e)
    (r : ℕ) (hr : 2 ≤ r) :
    (coarseBall S e (floorVertex e v) ((r-2)/2)).image (doubleVertex e) ⊆ refinedBall S e v r := by
  classical
  letI : Nonempty H := sheet_nonempty_of_coarse_vertex e (floorVertex e v)
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
  apply (mem_refinedBall S e v (doubleVertex e u) r).mpr
  have hv := fine_distance_to_double_floor_le_two e v
  have hd := double_distance_le_two S e (floorVertex e v) u
  have hu' := (mem_coarseBall S e (floorVertex e v) u ((r-2)/2)).mp hu
  have ht := (refined_connected S e).dist_triangle
    (u := v) (v := doubleVertex e (floorVertex e v)) (w := doubleVertex e u)
  omega

/-- Cardinality remains valid at r0or1; the false small-radius inclusion is avoided. -/
theorem floor_coarseBall_card_le_refinedBall (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (coarseBall S e (floorVertex e v) ((r-2)/2)).card ≤ (refinedBall S e v r).card := by
  classical
  by_cases hr : 2 ≤ r
  · calc
      _ = ((coarseBall S e (floorVertex e v) ((r-2)/2)).image (doubleVertex e)).card :=
        (Finset.card_image_of_injective _ (doubleVertex_injective e)).symm
      _ ≤ _ := Finset.card_le_card (doubled_floor_small_coarseBall_subset S e v r hr)
  · have hsmall : (r-2)/2=0 := by omega
    rw [hsmall,coarseBall_zero S e,Finset.card_singleton]
    exact refinedBall_card_pos S e v r

/-- Exact all-natural-radius comparison, with every finiteness hypothesis derived internally. -/
theorem coarse_refined_ball_card_comparison (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (v : RefinedVertex S.ratios e) (r : ℕ) :
    (coarseBall S e (floorVertex e v) ((r-2)/2)).card ≤ (refinedBall S e v r).card ∧
      (refinedBall S e v r).card ≤ 4*(max 1 b)^2*(coarseBall S e (floorVertex e v) r).card :=
  ⟨floor_coarseBall_card_le_refinedBall S e v r,refinedBall_card_le_max_coarseBall S e v r⟩

end
end FractionalDimension.CarrierUnitMesh