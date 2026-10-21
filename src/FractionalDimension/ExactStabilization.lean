import FractionalDimension.ActualNormalForm

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.CarrierGeometry

/-- Adding internal assigned walls changes neither endpoint hold indicator. -/
def AxisPlan.fillInternal {L s x : ℕ} (A : AxisPlan L s x) : AxisPlan L s x where
  a := A.a
  b := A.b
  walls := A.walls ∪ Finset.Ioc A.a A.b
  start_bounds := A.start_bounds
  finish_bounds := A.finish_bounds
  upper_lt := A.upper_lt
  wall_bounds := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact A.wall_bounds t ht
    · have := Finset.mem_Ioc.mp ht; omega

@[simp] theorem AxisPlan.fillInternal_length {L s x : ℕ} (A : AxisPlan L s x) :
    A.fillInternal.length = A.length := by
  classical
  simp [AxisPlan.length, AxisPlan.fillInternal]

/-- Saturation by internally crossed walls is an explicit feasible-plan
operation. It does not assume the desired stabilization equality. -/
def PairPlan.fillInternal {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : PairPlan encode c d k where
  X := P.X.fillInternal
  Y := P.Y.fillInternal
  covers := by
    intro i hi hdiff
    rcases P.covers i hi hdiff with ⟨t, ht, hg⟩ | ⟨t, ht, hg⟩
    · exact Or.inl ⟨t, Finset.mem_union_left _ ht, hg⟩
    · exact Or.inr ⟨t, Finset.mem_union_left _ ht, hg⟩

@[simp] theorem PairPlan.fillInternal_length {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : P.fillInternal.length = P.length := by
  simp [PairPlan.length, PairPlan.fillInternal]

/-- A sufficiently long axis plan has an internal wall of every fine order. -/
theorem AxisPlan.fine_gate_of_large_length {H : Type*} {b : ℕ} (S : SubdivisionData)
    (_encode : H ≃ DigitWord b S.ratios.length) {s x : ℕ} (A : AxisPlan S.length s x)
    (k r : ℕ) (hcut : 128 * suffixScale S.ratios k ≤ r)
    (hlarge : r ≤ 2*A.length) (i : Fin S.ratios.length) (hi : k ≤ i.val) :
    ∃ t ∈ A.fillInternal.walls, GateAt S.ratios i t := by
  classical
  have hq := S.suffixScale_pos k
  have hr : 128 ≤ r := by omega
  have hspan : r ≤ 8*(A.b-A.a) :=
    axisLength_forces_span A.a A.b s x _ _ r
      (by split_ifs <;> omega) (by split_ifs <;> omega) hr hlarge
  obtain ⟨t, ht, htB, hg⟩ :=
    long_span_crosses_fine_orders S k A.a (A.b-A.a) r hcut hspan i hi
  have hab : A.a ≤ A.b := A.start_bounds.1.trans A.start_bounds.2
  refine ⟨t, Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨ht, ?_⟩), hg⟩
  omega

/-- Exact fine stabilization for the copied actual carrier, at the explicit
cutoff. This is equality, not an additive or multiplicative comparison. -/
theorem coarseDistance_exact_at_cutoff {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k r : ℕ)
    (hr : (cellGraph S.ratios encode).dist c d = r)
    (hcut : 128 * suffixScale S.ratios k ≤ r) :
    coarseDistance S encode c d k = r := by
  classical
  obtain ⟨P, hP⟩ := (PairPlan.coarse_optimizer S encode c d k).1
  have hlarge : r ≤ 2*P.length := by
    rw [hP]
    exact coarseDistance_large_at_cutoff S encode c d k r hr hcut
  have hd : ∀ i, encode c.sheet i ≠ encode d.sheet i →
      (∃ t ∈ P.fillInternal.X.walls, GateAt S.ratios i t) ∨
      (∃ t ∈ P.fillInternal.Y.walls, GateAt S.ratios i t) := by
    intro i hi
    by_cases hik : i.val < k
    · exact P.fillInternal.covers i hik hi
    · have hik' : k ≤ i.val := by omega
      by_cases hxy : P.Y.length ≤ P.X.length
      · left
        have hX : r ≤ 2*P.X.length := by
          simpa only [PairPlan.length, max_eq_left hxy] using hlarge
        exact AxisPlan.fine_gate_of_large_length S encode P.X k r hcut hX i hik'
      · right
        have hY : r ≤ 2*P.Y.length := by
          simpa only [PairPlan.length, max_eq_right (by omega : P.X.length ≤ P.Y.length)] using hlarge
        exact AxisPlan.fine_gate_of_large_length S encode P.Y k r hcut hY i hik'
  obtain ⟨p, hp⟩ := P.fillInternal.realize_sheet d.sheet hd
  have he : (⟨d.sheet, d.x, d.y⟩ : Cell H S.length) = d := by cases d; rfl
  have hdist := (SimpleGraph.dist_le (p.copy rfl he)).trans_eq
    (SimpleGraph.Walk.length_copy p rfl he)
  rw [PairPlan.fillInternal_length, hP] at hp
  have hlo := (coarseDistance_correction S encode c d k).1
  omega

end FractionalDimension.CarrierGeometry
