import FractionalDimension.CarrierDigitRouting
import FractionalDimension.CarrierConfinement

set_option backward.isDefEq.respectTransparency false

/-!
# Actual fine-prefix fibers and their graph diameter

Fine sheet changes are realized by the already proved licensed return walks.
The number of original sheets with a fixed coarse prefix is computed exactly;
no ball-growth, covering, or diameter hypothesis is substituted for geometry.
-/

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

noncomputable def fineIndices (js : List ℕ) (k : ℕ) : Finset (Fin js.length) := by
  classical
  exact Finset.univ.filter (fun i => k ≤ i.val)

@[simp] theorem mem_fineIndices (js : List ℕ) (k : ℕ) (i : Fin js.length) :
    i ∈ fineIndices js k ↔ k ≤ i.val := by
  classical
  simp [fineIndices]

noncomputable def fineIndicesEquiv (js : List ℕ) (k : ℕ) :
    fineIndices js k ≃ Fin (js.drop k).length where
  toFun i := ⟨i.val.val - k, by
    have hi := (mem_fineIndices js k i.val).mp i.property
    have hbound := i.val.isLt
    have hlen := List.length_drop (i := k) (l := js)
    omega⟩
  invFun j := ⟨⟨k + j.val, by
    have hj := j.isLt
    have hlen := List.length_drop (i := k) (l := js)
    omega⟩, by
      apply (mem_fineIndices js k _).mpr
      change k ≤ k + j.val
      omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := (mem_fineIndices js k i.val).mp i.property
    dsimp
    omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

theorem fineIndices_card (js : List ℕ) (k : ℕ) :
    (fineIndices js k).card = js.length - k := by
  calc
    (fineIndices js k).card = Fintype.card (fineIndices js k) := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin (js.drop k).length) := Fintype.card_congr (fineIndicesEquiv js k)
    _ = js.length - k := by simp

/-- Exact fine suffix sum, with every actual original digit index included. -/
theorem fine_suffix_sum_eq (js : List ℕ) (k : ℕ) :
    (∑ i ∈ fineIndices js k, suffixScale js (i.val + 1)) =
      ∑ j : Fin (js.drop k).length, suffixScale (js.drop k) (j.val + 1) := by
  classical
  calc
    (∑ i ∈ fineIndices js k, suffixScale js (i.val + 1)) =
        ∑ i : fineIndices js k, suffixScale js (i.val.val + 1) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ j : Fin (js.drop k).length, suffixScale (js.drop k) (j.val + 1) := by
      apply Fintype.sum_equiv (fineIndicesEquiv js k)
      intro i
      have hi := (mem_fineIndices js k i.val).mp i.property
      simp only [suffixScale, List.drop_drop]
      congr 2
      dsimp [fineIndicesEquiv]
      omega

theorem fine_suffix_sum_bound (S : SubdivisionData) (k : ℕ) :
    2 * (∑ i ∈ fineIndices S.ratios k, suffixScale S.ratios (i.val + 1)) ≤
      suffixScale S.ratios k := by
  rw [fine_suffix_sum_eq]
  exact tail_child_suffix_sum_bound S k

/-- Equality of the actual coarse prefix digits, without any digitwise group law. -/
def SamePrefix {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g h : H) (k : ℕ) : Prop :=
  ∀ i : Fin m, i.val < k → encode g i = encode h i

/-- Prescribing all fine digits reaches exactly the desired original sheet. -/
theorem replace_fine_eq_target {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g target : H) (k : ℕ)
    (hprefix : SamePrefix encode g target k) :
    replaceDigits encode g target (fineIndices js k) = target := by
  classical
  apply encode.injective
  funext i
  rw [encode_replaceDigits]
  split_ifs with hi
  · rfl
  · apply hprefix i
    have hnot : ¬ k ≤ i.val := by simpa only [mem_fineIndices] using hi
    omega

/-- Every actual fine-prefix fiber has graph diameter at most 3*q_k. -/
theorem exists_same_prefix_sheet_walk {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (target : H) (k : ℕ)
    (hprefix : SamePrefix encode c.sheet target k) :
    ∃ p : (cellGraph S.ratios encode).Walk c ⟨target, c.x, c.y⟩,
      p.length ≤ 3 * suffixScale S.ratios k := by
  obtain ⟨p, hp⟩ := exists_replaceDigits_walk S encode c target (fineIndices S.ratios k)
  have hend : (⟨replaceDigits encode c.sheet target (fineIndices S.ratios k), c.x, c.y⟩ : Cell H S.length) =
      ⟨target, c.x, c.y⟩ := by
    apply Cell.ext
    · exact replace_fine_eq_target encode c.sheet target k hprefix
    · rfl
    · rfl
  refine ⟨p.copy rfl hend, ?_⟩
  simp only [SimpleGraph.Walk.length_copy]
  have hsum := fine_suffix_sum_bound S k
  omega

/-- Nearby coordinates on sheets with the same actual prefix remain close in
its genuine cell-intersection metric. -/
theorem exists_same_prefix_walk {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) (k : ℕ) (hprefix : SamePrefix encode c.sheet d.sheet k) :
    ∃ p : (cellGraph S.ratios encode).Walk c d,
      p.length ≤ 3 * suffixScale S.ratios k +
        coordinateGap c.x.val d.x.val + coordinateGap c.y.val d.y.val := by
  obtain ⟨p, hp⟩ := exists_same_prefix_sheet_walk S encode c d.sheet k hprefix
  obtain ⟨q, hq⟩ := exists_same_sheet_walk encode
    (⟨d.sheet, c.x, c.y⟩ : Cell H S.length) d rfl
  refine ⟨p.append q, ?_⟩
  simp only [SimpleGraph.Walk.length_append]
  dsimp at hq
  omega

/-- Arbitrary fine digit data is realized by an original sheet, keeping all
other prefix entries unchanged. -/
noncomputable def extendAllowedSheet {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m))
    (f : A → Fin b) : H := by
  classical
  exact encode.symm (fun i => if hi : i ∈ A then f ⟨i, hi⟩ else encode g i)

@[simp] theorem encode_extendAllowedSheet {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m))
    (f : A → Fin b) (i : Fin m) :
    encode (extendAllowedSheet encode g A f) i =
      if hi : i ∈ A then f ⟨i, hi⟩ else encode g i := by
  classical
  simp [extendAllowedSheet]

theorem extendAllowedSheet_mem {H : Type*} [Fintype H] {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m))
    (f : A → Fin b) : extendAllowedSheet encode g A f ∈ allowedSheets encode g A := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i hi
  simp [encode_extendAllowedSheet, hi]

/-- The allowed sheet count is exact, not merely an upper estimate. -/
theorem allowedSheets_card {H : Type*} [Fintype H] {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m)) :
    (allowedSheets encode g A).card = b ^ A.card := by
  classical
  apply Nat.le_antisymm (allowedSheets_card_le encode g A)
  let f : (A → Fin b) → allowedSheets encode g A :=
    fun u => ⟨extendAllowedSheet encode g A u, extendAllowedSheet_mem encode g A u⟩
  have hinj : Function.Injective f := by
    intro u v huv
    funext i
    have heq := congrArg (fun h : allowedSheets encode g A => encode h.val i.val) huv
    simpa [f, encode_extendAllowedSheet, i.property] using heq
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hc

noncomputable def prefixSheets {H : Type*} [Fintype H] {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (k : ℕ) : Finset H := by
  classical
  exact Finset.univ.filter (fun h => SamePrefix encode g h k)

theorem prefixSheets_eq_allowed {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (k : ℕ) :
    prefixSheets encode g k = allowedSheets encode g (fineIndices js k) := by
  classical
  ext h
  simp only [prefixSheets, allowedSheets, Finset.mem_filter, Finset.mem_univ, true_and,
    SamePrefix, mem_fineIndices, not_le]

theorem prefixSheets_card {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (k : ℕ) :
    (prefixSheets encode g k).card = b ^ (js.length - k) := by
  rw [prefixSheets_eq_allowed, allowedSheets_card, fineIndices_card]
end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.fineIndices_card
#print axioms FractionalDimension.CarrierGeometry.fine_suffix_sum_eq
#print axioms FractionalDimension.CarrierGeometry.fine_suffix_sum_bound
#print axioms FractionalDimension.CarrierGeometry.exists_same_prefix_sheet_walk
#print axioms FractionalDimension.CarrierGeometry.exists_same_prefix_walk
