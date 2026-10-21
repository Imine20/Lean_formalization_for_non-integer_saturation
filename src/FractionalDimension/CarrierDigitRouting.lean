import FractionalDimension.CarrierPaths
import FractionalDimension.CarrierGateArithmetic

/-!
# Quantitative licensed digit routing for the actual carrier

Nearest walls are proved arithmetically. Actual graph walks visit the licensed
wall, modify one original sheet digit, and return with the manuscript's 5*q cost.
No connectivity, diameter, ball-growth, or covering hypothesis is assumed.
-/

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

theorem suffixScale_factor (js : List ℕ) (i : Fin js.length) :
    suffixScale js i.val = js[i.val] * suffixScale js (i.val + 1) := by
  unfold suffixScale
  rw [List.drop_eq_getElem_cons i.isLt, List.prod_cons]

theorem SubdivisionData.suffixScale_pos (S : SubdivisionData) (k : ℕ) :
    0 < suffixScale S.ratios k := by
  let T : SubdivisionData :=
    { ratios := S.ratios.drop k
      three_le := fun j hj => S.three_le j (List.mem_of_mem_drop hj)
      odd := fun j hj => S.odd j (List.mem_of_mem_drop hj) }
  exact T.length_pos

/-- Every cell has a nearby genuine gate of each specified digit order. -/
theorem nearest_gate_of_subdivision (S : SubdivisionData)
    (i : Fin S.ratios.length) (x : ℕ) (hx : x < S.length) :
    ∃ t : ℕ, 0 < t ∧ t < S.length ∧ GateAt S.ratios i t ∧
      coordinateGap x (t - 1) ≤ 2 * suffixScale S.ratios (i.val + 1) := by
  have hq : 0 < suffixScale S.ratios (i.val + 1) := S.suffixScale_pos _
  have hj : 3 ≤ S.ratios[i.val] := S.three_le _ (List.getElem_mem i.isLt)
  have hparent : S.ratios[i.val] * suffixScale S.ratios (i.val + 1) ∣ S.length := by
    rw [← suffixScale_factor S.ratios i]
    simpa only [SubdivisionData.length, suffixScale, List.drop_zero] using
      (suffixScale_dvd (js := S.ratios) (Nat.zero_le i.val))
  obtain ⟨t, ht, htL, htq, hnot, hgap⟩ := CarrierGateArithmetic.nearest_gate
    (suffixScale S.ratios (i.val + 1)) S.ratios[i.val] S.length x hq hj hparent hx
  refine ⟨t, ht, htL, ⟨htq, ?_⟩, hgap⟩
  simpa only [suffixScale_factor S.ratios i] using hnot

/-- An actual return walk changes any chosen digit at cost at most 5*q_i. -/
theorem exists_digit_change_cost {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (i : Fin S.ratios.length) (a : Fin b) :
    ∃ p : (cellGraph S.ratios encode).Walk c
        ⟨changeDigit encode c.sheet i a, c.x, c.y⟩,
      p.length ≤ 5 * suffixScale S.ratios (i.val + 1) := by
  obtain ⟨t, ht, htL, hgate, hgap⟩ := nearest_gate_of_subdivision S i c.x.val c.x.isLt
  obtain ⟨p, hp⟩ := exists_digit_change_via_vertical_gate encode c i a t ht htL hgate
  refine ⟨p, hp.trans ?_⟩
  have hq := S.suffixScale_pos (i.val + 1)
  omega

/-- Geometric decay of the actual suffix products bounds the total fine travel. -/
theorem child_suffix_sum_bound (js : List ℕ) (hmin : ∀ j ∈ js, 3 ≤ j) :
    2 * (∑ i : Fin js.length, suffixScale js (i.val + 1)) ≤ js.prod := by
  induction js with
  | nil => simp [suffixScale]
  | cons j js ih =>
    have hj : 3 ≤ j := hmin j (by simp)
    have htail : ∀ k ∈ js, 3 ≤ k := fun k hk => hmin k (by simp [hk])
    have hsum := ih htail
    change 2 * (∑ i : Fin (js.length + 1), suffixScale (j :: js) (i.val + 1)) ≤ j * js.prod
    rw [Fin.sum_univ_succ]
    change 2 * (js.prod + ∑ i : Fin js.length, suffixScale js (i.val + 1)) ≤ j * js.prod
    have hmult : 3 * js.prod ≤ j * js.prod := Nat.mul_le_mul_right js.prod hj
    omega

/-- The same proved travel estimate applies after every actual cutoff index. -/
theorem tail_child_suffix_sum_bound (S : SubdivisionData) (k : ℕ) :
    2 * (∑ i : Fin (S.ratios.drop k).length,
      suffixScale (S.ratios.drop k) (i.val + 1)) ≤ suffixScale S.ratios k := by
  exact child_suffix_sum_bound (S.ratios.drop k)
    (fun j hj => S.three_le j (List.mem_of_mem_drop hj))

noncomputable def replaceDigits {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g target : H) (A : Finset (Fin m)) : H := by
  classical
  exact encode.symm (fun i => if i ∈ A then encode target i else encode g i)

@[simp] theorem encode_replaceDigits {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g target : H) (A : Finset (Fin m)) (i : Fin m) :
    encode (replaceDigits encode g target A) i = if i ∈ A then encode target i else encode g i := by
  classical
  simp [replaceDigits]

@[simp] theorem replaceDigits_empty {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g target : H) : replaceDigits encode g target ∅ = g := by
  classical
  apply encode.injective
  funext i
  simp

@[simp] theorem replaceDigits_univ {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g target : H) :
    replaceDigits encode g target Finset.univ = target := by
  classical
  apply encode.injective
  funext i
  simp

/-- Finite sheet updates are genuine single-digit changes in the original H. -/
theorem replaceDigits_insert {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g target : H) (A : Finset (Fin m)) (i : Fin m) :
    replaceDigits encode g target (insert i A) =
      changeDigit encode (replaceDigits encode g target A) i (encode target i) := by
  classical
  apply encode.injective
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

/-- Any finite set of sheet digits can be prescribed at the sum of the proved
individual return-walk costs, while the cell coordinates remain fixed. -/
theorem exists_replaceDigits_walk {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (target : H) (A : Finset (Fin S.ratios.length)) :
    ∃ p : (cellGraph S.ratios encode).Walk c
        ⟨replaceDigits encode c.sheet target A, c.x, c.y⟩,
      p.length ≤ 5 * (∑ i ∈ A, suffixScale S.ratios (i.val + 1)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have hend : c = (⟨replaceDigits encode c.sheet target ∅, c.x, c.y⟩ : Cell H S.length) := by
      simp
    exact ⟨SimpleGraph.Walk.nil.copy rfl hend,
      (SimpleGraph.Walk.length_copy
        (SimpleGraph.Walk.nil : (cellGraph S.ratios encode).Walk c c) rfl hend).le.trans
          (Nat.zero_le _)⟩
  | @insert i A hi ih =>
    obtain ⟨p, hp⟩ := ih
    let cA : Cell H S.length := ⟨replaceDigits encode c.sheet target A, c.x, c.y⟩
    obtain ⟨q, hq⟩ := exists_digit_change_cost S encode cA i (encode target i)
    have hend : (⟨changeDigit encode cA.sheet i (encode target i), cA.x, cA.y⟩ : Cell H S.length) =
        ⟨replaceDigits encode c.sheet target (insert i A), c.x, c.y⟩ := by
      apply Cell.ext
      · exact (replaceDigits_insert encode c.sheet target A i).symm
      · rfl
      · rfl
    have hlen : ((p.append q).copy rfl hend).length = p.length + q.length :=
      (SimpleGraph.Walk.length_copy (p.append q) rfl hend).trans
        (SimpleGraph.Walk.length_append p q)
    refine ⟨(p.append q).copy rfl hend, hlen.le.trans ?_⟩
    rw [Finset.sum_insert hi]
    omega

/-- Any original group sheet is reachable at fixed coordinates with bounded
summed suffix cost; this is a constructed graph walk, not a connectivity input. -/
theorem exists_sheet_change_walk {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (target : H) :
    ∃ p : (cellGraph S.ratios encode).Walk c ⟨target, c.x, c.y⟩,
      p.length ≤ 5 * (∑ i : Fin S.ratios.length, suffixScale S.ratios (i.val + 1)) := by
  obtain ⟨p, hp⟩ := exists_replaceDigits_walk S encode c target Finset.univ
  have hend : (⟨replaceDigits encode c.sheet target Finset.univ, c.x, c.y⟩ : Cell H S.length) =
      ⟨target, c.x, c.y⟩ := by
    apply Cell.ext
    · exact replaceDigits_univ encode c.sheet target
    · rfl
    · rfl
  exact ⟨p.copy rfl hend, (SimpleGraph.Walk.length_copy p rfl hend).le.trans hp⟩

/-- Actual carrier-cell diameter is at most five times the subdivision side. -/
theorem exists_walk_length_le_five_side {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) :
    ∃ p : (cellGraph S.ratios encode).Walk c d, p.length ≤ 5 * S.length := by
  have hnum (s L : ℕ) (hs : 2 * s ≤ L) : 5 * s + 2 * L ≤ 5 * L := by
    omega
  obtain ⟨p, hp⟩ := exists_sheet_change_walk S encode c d.sheet
  obtain ⟨q, hq⟩ := exists_same_sheet_walk encode
    (⟨d.sheet, c.x, c.y⟩ : Cell H S.length) d rfl
  have hlen := SimpleGraph.Walk.length_append p q
  refine ⟨p.append q, ?_⟩
  have hsum := child_suffix_sum_bound S.ratios S.three_le
  change 2 * (∑ i : Fin S.ratios.length, suffixScale S.ratios (i.val + 1)) ≤ S.length at hsum
  have hgap (a b : ℕ) (ha : a < S.length) (hb : b < S.length) :
      coordinateGap a b ≤ S.length := by
    unfold coordinateGap
    omega
  have hqgap : q.length = coordinateGap c.x.val d.x.val +
      coordinateGap c.y.val d.y.val := hq
  have hqbound : q.length ≤ 2 * S.length := by
    rw [hqgap]
    have hx := hgap c.x.val d.x.val c.x.isLt d.x.isLt
    have hy := hgap c.y.val d.y.val c.y.isLt d.y.isLt
    omega
  exact hlen.le.trans
    ((Nat.add_le_add hp hqbound).trans (hnum _ _ hsum))

theorem cellGraph_preconnected {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length) :
    (cellGraph S.ratios encode).Preconnected := by
  intro c d
  obtain ⟨p, _⟩ := exists_walk_length_le_five_side S encode c d
  exact ⟨p⟩

/-- Nonempty original sheet sets yield a genuinely connected complete carrier. -/
theorem cellGraph_connected {H : Type*} [Nonempty H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length) :
    (cellGraph S.ratios encode).Connected := by
  classical
  haveI : Nonempty (Cell H S.ratios.prod) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty H), ⟨0, S.length_pos⟩, ⟨0, S.length_pos⟩⟩⟩
  exact ⟨cellGraph_preconnected S encode⟩

theorem cellGraph_distance_le_five_side {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) : (cellGraph S.ratios encode).dist c d ≤ 5 * S.length := by
  obtain ⟨p, hp⟩ := exists_walk_length_le_five_side S encode c d
  exact (SimpleGraph.dist_le p).trans hp

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.suffixScale_factor
#print axioms FractionalDimension.CarrierGeometry.nearest_gate_of_subdivision
#print axioms FractionalDimension.CarrierGeometry.exists_digit_change_cost
#print axioms FractionalDimension.CarrierGeometry.child_suffix_sum_bound
#print axioms FractionalDimension.CarrierGeometry.tail_child_suffix_sum_bound

#print axioms FractionalDimension.CarrierGeometry.exists_replaceDigits_walk
#print axioms FractionalDimension.CarrierGeometry.exists_walk_length_le_five_side
#print axioms FractionalDimension.CarrierGeometry.cellGraph_connected
#print axioms FractionalDimension.CarrierGeometry.cellGraph_distance_le_five_side
