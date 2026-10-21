import FractionalDimension.AxisRealization

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.CarrierGeometry

/-- Concrete extrema and the finite walls assigned to one actual axis. -/
structure AxisPlan (L s x : ℕ) where
  a : ℕ
  b : ℕ
  walls : Finset ℕ
  start_bounds : a ≤ s ∧ s ≤ b
  finish_bounds : a ≤ x ∧ x ≤ b
  upper_lt : b < L
  wall_bounds : ∀ t ∈ walls, a ≤ t ∧ t ≤ b+1

namespace AxisPlan

noncomputable def length {L s x : ℕ} (A : AxisPlan L s x) : ℕ :=
  axisLength A.a A.b s x (if A.a ∈ A.walls then 1 else 0)
    (if A.b+1 ∈ A.walls then 1 else 0)

theorem word {L s x : ℕ} (A : AxisPlan L s x) :
    ∃ W : CoordinateWord A.length,
      W.cells 0 = s ∧ W.cells (Fin.last A.length) = x ∧
      (∀ k, A.a ≤ W.cells k ∧ W.cells k ≤ A.b) ∧
      (∀ t ∈ A.walls, ∃ k, W.walls k = t) := by
  obtain ⟨⟨W, hs, hx, hb, _, _, hw⟩, _⟩ :=
    coordinateWord_exact_minimum s x A.a A.b A.walls A.start_bounds A.finish_bounds A.wall_bounds
  exact ⟨W, hs, hx, hb, hw⟩

theorem length_le_of_word {L s x n : ℕ} (A : AxisPlan L s x) (W : CoordinateWord n)
    (hs : W.cells 0 = s) (hx : W.cells (Fin.last n) = x)
    (hb : ∀ k, A.a ≤ W.cells k ∧ W.cells k ≤ A.b)
    (ha : ∃ k, W.cells k = A.a) (hB : ∃ k, W.cells k = A.b)
    (hw : ∀ t ∈ A.walls, ∃ k, W.walls k = t) : A.length ≤ n :=
  (coordinateWord_exact_minimum s x A.a A.b A.walls A.start_bounds
    A.finish_bounds A.wall_bounds).2 n W hs hx hb ha hB hw

/-- Extract actual extrema and all actual licenses from a finite word. -/
theorem extract {L s x n : ℕ} (W : CoordinateWord n)
    (hs : W.cells 0 = s) (hx : W.cells (Fin.last n) = x)
    (hL : ∀ k, W.cells k < L) :
    ∃ A : AxisPlan L s x, A.length ≤ n ∧
      (∀ t, t ∈ A.walls ↔ ∃ k, W.walls k = t) := by
  classical
  obtain ⟨p, hp, hv, hw⟩ := W.exists_axisPath
  have pb (k) : p.low ≤ W.cells k ∧ W.cells k ≤ p.high :=
    p.visits_bounds ((hv _).mpr ⟨k, rfl⟩)
  have ha : ∃ k, W.cells k = p.low := (hv _).mp p.visits_low_high.1
  have hb : ∃ k, W.cells k = p.high := (hv _).mp p.visits_low_high.2
  have pL : p.high < L := by obtain ⟨k, hk⟩ := hb; rw [← hk]; exact hL k
  let A : AxisPlan L s x := {
    a := p.low
    b := p.high
    walls := Finset.univ.image W.walls
    start_bounds := by simpa only [hs] using pb 0
    finish_bounds := by simpa only [hx] using pb (Fin.last n)
    upper_lt := pL
    wall_bounds := by
      intro t ht
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      have h0 := pb k.castSucc
      have h1 := pb k.succ
      have hl := W.licensed k
      unfold LicensedWall at hl
      omega
  }
  have he (t) : t ∈ A.walls ↔ ∃ k, W.walls k = t := by simp [A]
  refine ⟨A, ?_, he⟩
  exact A.length_le_of_word W hs hx pb ha hb (fun t ht => (he t).mp ht)

end AxisPlan

/-- A genuine assignment/extrema competitor, covering just the required
prefix digits. The assignment data contains walls, never metric conclusions. -/
structure PairPlan {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c d : Cell H js.prod) (k : ℕ) where
  X : AxisPlan js.prod c.x.val d.x.val
  Y : AxisPlan js.prod c.y.val d.y.val
  covers : ∀ i : Fin js.length, i.val < k → encode c.sheet i ≠ encode d.sheet i →
    (∃ t ∈ X.walls, GateAt js i t) ∨ (∃ t ∈ Y.walls, GateAt js i t)

namespace PairPlan

noncomputable def length {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) : ℕ := max P.X.length P.Y.length

/-- A pair of axis plans realizes any endpoint sheet for which its walls
cover all differing digits. -/
theorem realize_sheet {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) (target : H)
    (hd : ∀ i, encode c.sheet i ≠ encode target i →
      (∃ t ∈ P.X.walls, GateAt js i t) ∨ (∃ t ∈ P.Y.walls, GateAt js i t)) :
    ∃ p : (cellGraph js encode).Walk c ⟨target, d.x, d.y⟩, p.length ≤ P.length := by
  classical
  obtain ⟨X, hx0, hx1, hxB, hxW⟩ := P.X.word
  obtain ⟨Y, hy0, hy1, hyB, hyW⟩ := P.Y.word
  let U := X.pad P.length (Nat.le_max_left _ _)
  let V := Y.pad P.length (Nat.le_max_right _ _)
  have hUL : ∀ j, U.cells j < js.prod := by
    intro j; exact lt_of_le_of_lt (hxB _).2 P.X.upper_lt
  have hVL : ∀ j, V.cells j < js.prod := by
    intro j; exact lt_of_le_of_lt (hyB _).2 P.Y.upper_lt
  have hlicenses : ∀ i, encode c.sheet i ≠ encode target i →
      ∃ j, GateAt js i (U.walls j) ∨ GateAt js i (V.walls j) := by
    intro i hi
    rcases hd i hi with ⟨t, ht, hg⟩ | ⟨t, ht, hg⟩
    · obtain ⟨j, hj⟩ := X.pad_license P.length (Nat.le_max_left _ _) t (hxW t ht)
      have hj' : U.walls j = t := hj
      exact ⟨j, Or.inl (by rw [hj']; exact hg)⟩
    · obtain ⟨j, hj⟩ := Y.pad_license P.length (Nat.le_max_right _ _) t (hyW t ht)
      have hj' : V.walls j = t := hj
      exact ⟨j, Or.inr (by rw [hj']; exact hg)⟩
  obtain ⟨p, hp⟩ := coordinateWords_realize encode U V c.sheet target hUL hVL hlicenses
  have he0 : (⟨c.sheet, ⟨U.cells 0, hUL 0⟩, ⟨V.cells 0, hVL 0⟩⟩ : Cell H js.prod) = c := by
    apply Cell.ext
    · rfl
    · apply Fin.ext
      change U.cells 0 = c.x.val
      exact (X.pad_start P.length (Nat.le_max_left _ _)).trans hx0
    · apply Fin.ext
      change V.cells 0 = c.y.val
      exact (Y.pad_start P.length (Nat.le_max_right _ _)).trans hy0
  have he1 : (⟨target, ⟨U.cells (Fin.last P.length), hUL _⟩,
      ⟨V.cells (Fin.last P.length), hVL _⟩⟩ : Cell H js.prod) = ⟨target, d.x, d.y⟩ := by
    apply Cell.ext
    · rfl
    · apply Fin.ext
      change U.cells (Fin.last P.length) = d.x.val
      exact (X.pad_finish P.length (Nat.le_max_left _ _)).trans hx1
    · apply Fin.ext
      change V.cells (Fin.last P.length) = d.y.val
      exact (Y.pad_finish P.length (Nat.le_max_right _ _)).trans hy1
  exact ⟨p.copy he0 he1, by simpa using hp⟩

/-- Coarse plans are actual walks to a same-prefix endpoint. Fine digits are
preserved by the sheet construction, so no fine correction is assumed. -/
theorem realize_prefix {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod} {k : ℕ}
    (P : PairPlan encode c d k) :
    ∃ target : H, SamePrefix encode target d.sheet k ∧
      ∃ p : (cellGraph js encode).Walk c ⟨target, d.x, d.y⟩, p.length ≤ P.length := by
  classical
  let target : H := encode.symm (fun i => if i.val < k then encode d.sheet i else encode c.sheet i)
  have ht (i : Fin js.length) : encode target i =
      if i.val < k then encode d.sheet i else encode c.sheet i := by simp [target]
  refine ⟨target, ?_, ?_⟩
  · intro i hi; simp only [ht, if_pos hi]
  · apply P.realize_sheet target
    intro i hi
    have hik : i.val < k := by by_contra hn; exact hi (by simp [ht, hn])
    exact P.covers i hik (by simpa only [ht, if_pos hik] using hi)

/-- Actual walk extraction, retaining its true coordinate extrema. -/
theorem extract_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) {c d : Cell H js.prod} (k : ℕ)
    (target : H) (ht : SamePrefix encode target d.sheet k)
    (p : (cellGraph js encode).Walk c ⟨target, d.x, d.y⟩) :
    ∃ P : PairPlan encode c d k, P.length ≤ p.length := by
  classical
  obtain ⟨T, hs, hf⟩ := exists_licensedTrace_of_walk encode p
  have hx0 : T.xWord.cells 0 = c.x.val := by simp only [LicensedTrace.xWord, hs]
  have hx1 : T.xWord.cells (Fin.last p.length) = d.x.val := by simp only [LicensedTrace.xWord, hf]
  have hy0 : T.yWord.cells 0 = c.y.val := by simp only [LicensedTrace.yWord, hs]
  have hy1 : T.yWord.cells (Fin.last p.length) = d.y.val := by simp only [LicensedTrace.yWord, hf]
  obtain ⟨X, hX, hXwalls⟩ := AxisPlan.extract T.xWord hx0 hx1 (fun j => (T.cells j).x.isLt)
  obtain ⟨Y, hY, hYwalls⟩ := AxisPlan.extract T.yWord hy0 hy1 (fun j => (T.cells j).y.isLt)
  let P : PairPlan encode c d k := {
    X := X
    Y := Y
    covers := by
      intro i hi hdiff
      have htDiff : encode (T.cells 0).sheet i ≠ encode (T.cells (Fin.last p.length)).sheet i := by
        simpa only [hs, hf, ht i hi] using hdiff
      obtain ⟨j, hj⟩ := T.differing_digit_license i htDiff
      rcases hj with hgate | hgate
      · exact Or.inl ⟨T.wallX j, (hXwalls _).mpr ⟨j, rfl⟩, hgate⟩
      · exact Or.inr ⟨T.wallY j, (hYwalls _).mpr ⟨j, rfl⟩, hgate⟩
  }
  exact ⟨P, max_le hX hY⟩

/-- The concrete coarse endpoint relaxation equals the minimum over the
manuscript's feasible wall assignments and coordinate extrema. -/
theorem coarse_optimizer {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k : ℕ) :
    (∃ P : PairPlan encode c d k, P.length = coarseDistance S encode c d k) ∧
    (∀ P : PairPlan encode c d k, coarseDistance S encode c d k ≤ P.length) := by
  have lower (P : PairPlan encode c d k) : coarseDistance S encode c d k ≤ P.length := by
    obtain ⟨target, ht, p, hp⟩ := P.realize_prefix
    have hh := coarseDistance_le_of_walk S encode c d k _ ⟨target, ht, p, rfl⟩
    omega
  refine ⟨?_, lower⟩
  obtain ⟨target, ht, p, hp⟩ := coarseDistance_optimizer S encode c d k
  obtain ⟨P, hP⟩ := extract_walk encode k target ht p
  exact ⟨P, by have := lower P; omega⟩

/-- Full digit coverage yields the exact actual graph-distance normal form. -/
theorem actual_optimizer {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) :
    (∃ P : PairPlan encode c d S.ratios.length,
      P.length = (cellGraph S.ratios encode).dist c d) ∧
    (∀ P : PairPlan encode c d S.ratios.length,
      (cellGraph S.ratios encode).dist c d ≤ P.length) := by
  have lower (P : PairPlan encode c d S.ratios.length) :
      (cellGraph S.ratios encode).dist c d ≤ P.length := by
    obtain ⟨p, hp⟩ := P.realize_sheet d.sheet (fun i hi => P.covers i i.isLt hi)
    have he : (⟨d.sheet, d.x, d.y⟩ : Cell H S.length) = d := by cases d; rfl
    have hh := SimpleGraph.dist_le (p.copy rfl he)
    simp only [SimpleGraph.Walk.length_copy] at hh
    omega
  refine ⟨?_, lower⟩
  obtain ⟨p, hp⟩ := (cellGraph_preconnected S encode c d).exists_walk_length_eq_dist
  have he : (⟨d.sheet, d.x, d.y⟩ : Cell H S.length) = d := by cases d; rfl
  obtain ⟨P, hP⟩ := extract_walk encode S.ratios.length d.sheet (fun _ _ => rfl) (p.copy rfl he.symm)
  have hh := lower P
  simp only [SimpleGraph.Walk.length_copy, hp] at hP
  exact ⟨P, by omega⟩

end PairPlan
end FractionalDimension.CarrierGeometry
