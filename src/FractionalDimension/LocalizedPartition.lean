import FractionalDimension.Correctability
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

set_option linter.unusedSectionVars false

namespace FractionalDimension.LocalizedPartition

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- Signed distance is negative inside, zero on the sphere, positive outside. -/
def signed (d : I → V → ℕ) (t : I → ℕ) (i : I) (v : V) : ℤ :=
  (d i v : ℤ) - (t i : ℤ)

/-- Ordered pairs, including all three offsets, exactly as in the manuscript. -/
def Junction (d : I → V → ℕ) (t : I → ℕ) (v : V) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
    (d i v : ℤ) = (t i : ℤ) + δ ∧ d j v = t j

variable (d : I → V → ℕ) (t : I → ℕ)

theorem junction_of_near_zero {v : V} {i j : I} (hne : i ≠ j)
    (hi : -1 ≤ signed d t i v) (hi' : signed d t i v ≤ 1)
    (hj : d j v = t j) : Junction d t v := by
  refine ⟨i, j, hne, signed d t i v, ?_, ?_, hj⟩
  · omega
  · unfold signed; omega

theorem unique_zero {v : V} (hv : ¬ Junction d t v)
    {i j : I} (hi : d i v = t i) (hj : d j v = t j) : i = j := by
  by_contra h
  exact hv (junction_of_near_zero d t h (by simp [signed, hi])
    (by simp [signed, hi]) hj)

noncomputable def plus (v : V) (i : I) : ZMod 2 :=
  if d i v < t i then 1 else 0

noncomputable def parity (v : V) : ZMod 2 := ∑ i, plus d t v i

/-- At a zero coordinate insert the original plus parity. With one zero this
is exactly the unique sign that gives even parity. -/
noncomputable def completed (v : V) (i : I) : ZMod 2 :=
  plus d t v i + if d i v = t i then parity d t v else 0

def NoZero (v : V) : Prop := ∀ i, d i v ≠ t i

def IsA (v : V) : Prop := ¬ Junction d t v ∧ NoZero d t v ∧ parity d t v = 1

def IsB (v : V) : Prop := ¬ Junction d t v ∧ ¬ (NoZero d t v ∧ parity d t v = 1)

noncomputable def ABlock (f : I → ZMod 2) : Set V :=
  {v | IsA d t v ∧ plus d t v = f}
noncomputable def BBlock (f : I → ZMod 2) : Set V :=
  {v | IsB d t v ∧ completed d t v = f}

theorem tripartition (v : V) :
    (IsA d t v ∨ IsB d t v ∨ Junction d t v) ∧
    ¬ (IsA d t v ∧ IsB d t v) ∧
    ¬ (IsA d t v ∧ Junction d t v) ∧
    ¬ (IsB d t v ∧ Junction d t v) := by
  classical
  unfold IsA IsB
  tauto

theorem completed_eq_plus {v : V} (h : NoZero d t v) :
    completed d t v = plus d t v := by
  funext i
  simp [completed, h i]

theorem sum_completed_zero {v : V} (hv : IsB d t v) :
    ∑ i, completed d t v i = 0 := by
  classical
  by_cases hz : NoZero d t v
  · rw [completed_eq_plus d t hz]
    have h := hv.2
    have hp : parity d t v ≠ 1 := fun hp => h ⟨hz, hp⟩
    have : parity d t v = 0 := by
      have hh := (parity d t v).val_lt
      have he := ZMod.natCast_zmod_val (parity d t v)
      interval_cases (parity d t v).val <;> simp_all
    exact this
  · obtain ⟨j, hj⟩ : ∃ j, d j v = t j := by simpa [NoZero] using hz
    have hs : (∑ i, if d i v = t i then parity d t v else 0) = parity d t v := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij
        have hi : d i v ≠ t i := fun hi => hij (unique_zero d t hv.1 hi hj)
        simp [hi]
      · simp
    simp only [completed, Finset.sum_add_distrib]
    rw [hs]
    change parity d t v + parity d t v = 0
    exact CharTwo.add_self_eq_zero _


/-- Equal sums prevent two patterns from differing at exactly one coordinate. -/
theorem eq_of_sum_eq_of_eq_off (f g : I → ZMod 2) (i : I)
    (hs : ∑ k, f k = ∑ k, g k) (h : ∀ k, k ≠ i → f k = g k) : f = g := by
  classical
  have he : (∑ k, (f k - g k)) = f i - g i := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      simp [h k hki]
    · simp
  rw [Finset.sum_sub_distrib, hs, sub_self] at he
  have hi := sub_eq_zero.mp he.symm
  funext k
  by_cases hk : k = i
  · simpa [hk] using hi
  · exact h k hk

theorem two_differences (f g : I → ZMod 2)
    (hs : ∑ k, f k = ∑ k, g k) (hne : f ≠ g) :
    ∃ i j, i ≠ j ∧ f i ≠ g i ∧ f j ≠ g j := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := Function.ne_iff.mp hne
  have hj : ∃ j, j ≠ i ∧ f j ≠ g j := by
    by_contra hh
    apply hne (eq_of_sum_eq_of_eq_off f g i hs ?_)
    intro j hji
    by_contra hd
    exact hh ⟨j, hji, hd⟩
  obtain ⟨j, hji, hj⟩ := hj
  exact ⟨i, j, Ne.symm hji, hi, hj⟩

/-- The integer graph metric condition, in both directions. -/
def Lip (u v : V) : Prop :=
  ∀ i, d i u ≤ d i v + 1 ∧ d i v ≤ d i u + 1

theorem plus_eq_of_nonzero {u v : V} (h : Lip d u v) (i : I)
    (hu : d i u ≠ t i) (hv : d i v ≠ t i) :
    plus d t u i = plus d t v i := by
  have hh := h i
  unfold plus
  split_ifs <;> first | rfl | omega

/-- Opposite endpoint zeros use the reversed ordered pair (j,i) at u. -/
theorem zero_neighbor_unique {u v : V} (hu : ¬ Junction d t u)
    (h : Lip d u v) {i j : I} (hi : d i u = t i) (hj : d j v = t j) : i = j := by
  by_contra hne
  have hh := h j
  apply hu (junction_of_near_zero d t (Ne.symm hne) ?_ ?_ hi)
  · unfold signed; omega
  · unfold signed; omega

theorem A_edge_pattern {u v : V} (hu : IsA d t u) (hv : IsA d t v)
    (h : Lip d u v) : plus d t u = plus d t v := by
  funext i
  exact plus_eq_of_nonzero d t h i (hu.2.1 i) (hv.2.1 i)

theorem B_edge_pattern {u v : V} (hu : IsB d t u) (hv : IsB d t v)
    (h : Lip d u v) : completed d t u = completed d t v := by
  classical
  have hzcase : ∀ {u v : V}, IsB d t u → IsB d t v → Lip d u v →
      (∃ i, d i u = t i) → completed d t u = completed d t v := by
    intro u v hu hv h hz
    obtain ⟨i, hi⟩ := hz
    apply eq_of_sum_eq_of_eq_off _ _ i
    · rw [sum_completed_zero d t hu, sum_completed_zero d t hv]
    · intro k hki
      have hku : d k u ≠ t k := fun hk =>
        hki (unique_zero d t hu.1 hk hi)
      have hkv : d k v ≠ t k := fun hk =>
        hki (zero_neighbor_unique d t hu.1 h hi hk).symm
      simp only [completed, if_neg hku, if_neg hkv, add_zero]
      exact plus_eq_of_nonzero d t h k hku hkv
  by_cases hu0 : ∃ i, d i u = t i
  · exact hzcase hu hv h hu0
  by_cases hv0 : ∃ i, d i v = t i
  · exact (hzcase hv hu (fun i => ⟨(h i).2, (h i).1⟩) hv0).symm
  have hnu : NoZero d t u := by simpa [NoZero] using hu0
  have hnv : NoZero d t v := by simpa [NoZero] using hv0
  rw [completed_eq_plus d t hnu, completed_eq_plus d t hnv]
  funext i
  exact plus_eq_of_nonzero d t h i (hnu i) (hnv i)

theorem A_separated {f g : I → ZMod 2} (hfg : f ≠ g)
    {u v : V} (hu : u ∈ ABlock d t f) (hv : v ∈ ABlock d t g) : ¬ Lip d u v := by
  intro h
  apply hfg
  exact hu.2.symm.trans ((A_edge_pattern d t hu.1 hv.1 h).trans hv.2)

theorem B_separated {f g : I → ZMod 2} (hfg : f ≠ g)
    {u v : V} (hu : u ∈ BBlock d t f) (hv : v ∈ BBlock d t g) : ¬ Lip d u v := by
  intro h
  apply hfg
  exact hu.2.symm.trans ((B_edge_pattern d t hu.1 hv.1 h).trans hv.2)

theorem completed_one_le {v : V} {i : I} (h : completed d t v i = 1) :
    d i v ≤ t i := by
  by_contra hn
  have hlt : ¬ d i v < t i := by omega
  have hne : d i v ≠ t i := by omega
  simp [completed, plus, hlt, hne] at h

theorem A_block_ball (cover : ∀ v, ∃ i, d i v < t i)
    {f : I → ZMod 2} {v : V} (hv : v ∈ ABlock d t f) :
    ∃ i, ∀ u ∈ ABlock d t f, d i u ≤ t i := by
  obtain ⟨i, hi⟩ := cover v
  have hf : f i = 1 := by rw [← hv.2]; simp [plus, hi]
  refine ⟨i, ?_⟩
  intro u hu
  have hp : plus d t u i = 1 := by rw [hu.2, hf]
  by_contra hn
  have hlt : ¬ d i u < t i := by omega
  simp [plus, hlt] at hp

theorem B_block_ball (cover : ∀ v, ∃ i, d i v < t i)
    {f : I → ZMod 2} {v : V} (hv : v ∈ BBlock d t f) :
    ∃ i, ∀ u ∈ BBlock d t f, d i u ≤ t i := by
  obtain ⟨i, hi⟩ := cover v
  have hne : d i v ≠ t i := by omega
  have hf : f i = 1 := by rw [← hv.2]; simp [completed, plus, hi, hne]
  refine ⟨i, ?_⟩
  intro u hu
  apply completed_one_le d t
  rw [hu.2, hf]


/-- The actual three signs in the manuscript: plus inside, zero on the sphere,
minus outside. The bit `plus` is precisely its plus indicator. -/
def sign (v : V) (i : I) : ℤ :=
  if d i v < t i then 1 else if d i v = t i then 0 else -1

theorem sign_values (v : V) (i : I) :
    sign d t v i = -1 ∨ sign d t v i = 0 ∨ sign d t v i = 1 := by
  unfold sign
  split_ifs <;> simp

theorem sign_zero_iff (v : V) (i : I) : sign d t v i = 0 ↔ d i v = t i := by
  unfold sign
  split_ifs <;> simp_all
  omega

theorem sign_plus_iff (v : V) (i : I) : sign d t v i = 1 ↔ d i v < t i := by
  unfold sign
  split_ifs <;> simp_all

theorem parity_card (v : V) :
    parity d t v = ((Finset.univ.filter (fun i => d i v < t i)).card : ZMod 2) := by
  classical
  simp [parity, plus]

/-- The completed sign is encoded by 1 for plus and 0 for minus. At a unique
zero it is the unique even extension of the original nonzero coordinates. -/
theorem completion_unique {v : V} (hv : ¬ Junction d t v)
    {j : I} (hj : d j v = t j) (g : I → ZMod 2)
    (hg : ∑ i, g i = 0)
    (hkeep : ∀ i, i ≠ j → g i = plus d t v i) : g = completed d t v := by
  have hb : IsB d t v := ⟨hv, fun h => h.1 j hj⟩
  apply eq_of_sum_eq_of_eq_off _ _ j
  · rw [hg, sum_completed_zero d t hb]
  · intro i hij
    have hi : d i v ≠ t i := fun hi => hij (unique_zero d t hv hi hj)
    simp [completed, hi, hkeep i hij]

theorem sign_minus_iff (v : V) (i : I) : sign d t v i = -1 ↔ t i < d i v := by
  unfold sign
  split_ifs <;> simp_all <;> omega

theorem A_odd {v : V} (hv : IsA d t v) :
    Odd (Finset.univ.filter (fun i => d i v < t i)).card := by
  classical
  apply ZMod.natCast_eq_one_iff_odd.mp
  rw [← parity_card d t v]
  exact hv.2.2

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hh := a.val_lt
  have he := ZMod.natCast_zmod_val a
  interval_cases a.val <;> simp_all

theorem sum_pattern_card (f : I → ZMod 2) :
    (∑ i, f i) = ((Finset.univ.filter (fun i => f i = 1)).card : ZMod 2) := by
  classical
  have he : f = fun i => if f i = 1 then 1 else 0 := by
    funext i
    rcases bit_cases (f i) with h | h <;> simp [h]
  conv_lhs => rw [he]
  simp

theorem B_even {v : V} (hv : IsB d t v) :
    Even (Finset.univ.filter (fun i => completed d t v i = 1)).card := by
  classical
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← sum_pattern_card, sum_completed_zero d t hv]

theorem B_completed_two_plus (cover : ∀ v, ∃ i, d i v < t i)
    {v : V} (hv : IsB d t v) :
    ∃ i j, i ≠ j ∧ completed d t v i = 1 ∧ completed d t v j = 1 := by
  classical
  obtain ⟨i, hi⟩ := cover v
  have hne : d i v ≠ t i := by omega
  have hp : completed d t v i = 1 := by simp [completed, plus, hi, hne]
  have hj : ∃ j, j ≠ i ∧ completed d t v j = 1 := by
    by_contra hh
    have hz : ∀ j, j ≠ i → completed d t v j = 0 := by
      intro j hji
      rcases bit_cases (completed d t v j) with h | h
      · exact h
      · exact (hh ⟨j, hji, h⟩).elim
    have hs : (∑ j, completed d t v j) = completed d t v i := by
      apply Finset.sum_eq_single i
      · intro j _ hji; exact hz j hji
      · simp
    rw [sum_completed_zero d t hv, hp] at hs
    exact zero_ne_one hs
  obtain ⟨j, hji, hj⟩ := hj
  exact ⟨i, j, Ne.symm hji, hp, hj⟩

/-- Decode a binary pattern as actual minus/plus signs. -/
def patternSign (f : I → ZMod 2) (i : I) : ℤ := if f i = 1 then 1 else -1

noncomputable def completedSign (v : V) : I → ℤ := patternSign (completed d t v)

theorem patternSign_injective : Function.Injective (patternSign (I := I)) := by
  intro f g h
  funext i
  have hi := congrFun h i
  rcases bit_cases (f i) with hf | hf <;>
    rcases bit_cases (g i) with hg | hg <;> simp_all [patternSign]

theorem sign_eq_patternSign {v : V} (hv : NoZero d t v) :
    sign d t v = patternSign (plus d t v) := by
  funext i
  unfold sign patternSign plus
  split_ifs <;> simp_all [hv i]

theorem completedSign_keeps_nonzero {v : V} {i : I} (hi : d i v ≠ t i) :
    completedSign d t v i = sign d t v i := by
  unfold completedSign patternSign completed sign plus
  simp only [if_neg hi, add_zero]
  split_ifs <;> simp_all

theorem ABlock_actual_signs (f : I → ZMod 2) (v : V) :
    v ∈ ABlock d t f ↔ IsA d t v ∧ sign d t v = patternSign f := by
  constructor
  · rintro ⟨hv, hf⟩
    exact ⟨hv, (sign_eq_patternSign d t hv.2.1).trans (congrArg patternSign hf)⟩
  · rintro ⟨hv, hf⟩
    refine ⟨hv, patternSign_injective ?_⟩
    exact (sign_eq_patternSign d t hv.2.1).symm.trans hf

theorem BBlock_actual_signs (f : I → ZMod 2) (v : V) :
    v ∈ BBlock d t f ↔ IsB d t v ∧ completedSign d t v = patternSign f := by
  constructor
  · rintro ⟨hv, hf⟩
    exact ⟨hv, congrArg patternSign hf⟩
  · rintro ⟨hv, hf⟩
    exact ⟨hv, patternSign_injective hf⟩

theorem A_blocks_disjoint {f g : I → ZMod 2} (hfg : f ≠ g) :
    Disjoint (ABlock d t f) (ABlock d t g) := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  exact hfg (hv.2.symm.trans hw.2)

theorem B_blocks_disjoint {f g : I → ZMod 2} (hfg : f ≠ g) :
    Disjoint (BBlock d t f) (BBlock d t g) := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  exact hfg (hv.2.symm.trans hw.2)

end FractionalDimension.LocalizedPartition

namespace FractionalDimension.GeneratingPresentation

/-- Iteration of the arbitrary-generator union rule over finitely many blocks. -/
theorem correctable_biUnion_of_separated {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {K : Type*} [DecidableEq K]
    (s : Finset K) (U : K → Finset (Fin n))
    (hc : ∀ k ∈ s, C.Correctable (U k))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ u ∈ U i, ∀ v ∈ U j, ¬ P.graph.Adj u v) :
    C.Correctable (s.biUnion U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty]
    intro p hp _
    have he : p = 0 := by
      apply Prod.ext <;> funext i
      · exact (hp i (by simp)).1
      · exact (hp i (by simp)).2
    rw [he]
    exact C.stabilizer.zero_mem
  | @insert k s hk ih =>
    rw [Finset.biUnion_insert]
    apply P.correctable_union_of_separated (hc k (by simp))
    · apply ih
      · intro i hi; exact hc i (by simp [hi])
      · intro i hi j hj; exact hd i (by simp [hi]) j (by simp [hj])
      · intro i hi j hj; exact hs i (by simp [hi]) j (by simp [hj])
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp
        (hd k (by simp) j (by simp [hj]) (by intro h; subst j; exact hk hj)) hu huj
    · intro u hu v hv
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
      exact hs k (by simp) j (by simp [hj])
        (by intro h; subst j; exact hk hj) u hu v hvj

end FractionalDimension.GeneratingPresentation

namespace FractionalDimension.LocalizedPartition

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def regionA (d : I → Fin n → ℕ) (t : I → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (IsA d t)
noncomputable def regionB (d : I → Fin n → ℕ) (t : I → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (IsB d t)
noncomputable def regionJ (d : I → Fin n → ℕ) (t : I → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Junction d t)

noncomputable def finiteABlock (d : I → Fin n → ℕ) (t : I → ℕ)
    (f : I → ZMod 2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ ABlock d t f)
noncomputable def finiteBBlock (d : I → Fin n → ℕ) (t : I → ℕ)
    (f : I → ZMod 2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ BBlock d t f)

noncomputable def ball (G : SimpleGraph (Fin n)) (x : Fin n) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.dist x v ≤ t)

theorem graph_lip (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x : I → Fin n) {u v : Fin n} (h : G.Adj u v) :
    Lip (fun i v => G.dist (x i) v) u v := by
  intro i
  have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have h2 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  constructor
  · have hh := hG.dist_triangle (u := x i) (v := v) (w := u)
    simpa [h2] using hh
  · have hh := hG.dist_triangle (u := x i) (v := u) (w := v)
    simpa [h1] using hh


theorem correctable_empty {C : BinaryStabilizer n} :
    C.Correctable (∅ : Finset (Fin n)) := by
  intro p hp _
  have he : p = 0 := by
    apply Prod.ext <;> funext i
    · exact (hp i (by simp)).1
    · exact (hp i (by simp)).2
  rw [he]
  exact C.stabilizer.zero_mem

theorem regionA_eq_blocks (d : I → Fin n → ℕ) (t : I → ℕ) :
    regionA d t = Finset.univ.biUnion (finiteABlock d t) := by
  classical
  ext v
  constructor
  · intro hv
    have hv' : IsA d t v := (Finset.mem_filter.mp hv).2
    apply Finset.mem_biUnion.mpr
    refine ⟨plus d t v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ v, hv', rfl⟩
  · intro hv
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hv
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ v, (Finset.mem_filter.mp hf).2.1⟩

theorem regionA_correctable {C : BinaryStabilizer n} (P : GeneratingPresentation C)
    (x : I → Fin n) (t : I → ℕ) (hG : P.graph.Connected)
    (cover : ∀ v, ∃ i, P.graph.dist (x i) v < t i)
    (hball : ∀ i, C.Correctable (ball P.graph (x i) (t i))) :
    C.Correctable (regionA (fun i v => P.graph.dist (x i) v) t) := by
  classical
  let d : I → Fin n → ℕ := fun i v => P.graph.dist (x i) v
  change C.Correctable (regionA d t)
  rw [regionA_eq_blocks]
  apply P.correctable_biUnion_of_separated
  · intro f _
    by_cases hnon : (finiteABlock d t f).Nonempty
    · obtain ⟨v, hv⟩ := hnon
      have hv' : v ∈ ABlock d t f := (Finset.mem_filter.mp hv).2
      obtain ⟨i, hi⟩ := A_block_ball d t cover hv'
      apply (hball i).mono
      intro u hu
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ u, hi u (Finset.mem_filter.mp hu).2⟩
    · have he : finiteABlock d t f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      rw [he]
      exact correctable_empty
  · intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hf := (Finset.mem_filter.mp hv).2.2
    have hg := (Finset.mem_filter.mp hw).2.2
    exact hfg (hf.symm.trans hg)
  · intro f _ g _ hfg u hu v hv hadj
    exact A_separated d t hfg (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (graph_lip P.graph hG x hadj)

theorem regionB_eq_blocks (d : I → Fin n → ℕ) (t : I → ℕ) :
    regionB d t = Finset.univ.biUnion (finiteBBlock d t) := by
  classical
  ext v
  constructor
  · intro hv
    have hv' : IsB d t v := (Finset.mem_filter.mp hv).2
    apply Finset.mem_biUnion.mpr
    refine ⟨completed d t v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ v, hv', rfl⟩
  · intro hv
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hv
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ v, (Finset.mem_filter.mp hf).2.1⟩

theorem regionB_correctable {C : BinaryStabilizer n} (P : GeneratingPresentation C)
    (x : I → Fin n) (t : I → ℕ) (hG : P.graph.Connected)
    (cover : ∀ v, ∃ i, P.graph.dist (x i) v < t i)
    (hball : ∀ i, C.Correctable (ball P.graph (x i) (t i))) :
    C.Correctable (regionB (fun i v => P.graph.dist (x i) v) t) := by
  classical
  let d : I → Fin n → ℕ := fun i v => P.graph.dist (x i) v
  change C.Correctable (regionB d t)
  rw [regionB_eq_blocks]
  apply P.correctable_biUnion_of_separated
  · intro f _
    by_cases hnon : (finiteBBlock d t f).Nonempty
    · obtain ⟨v, hv⟩ := hnon
      have hv' : v ∈ BBlock d t f := (Finset.mem_filter.mp hv).2
      obtain ⟨i, hi⟩ := B_block_ball d t cover hv'
      apply (hball i).mono
      intro u hu
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ u, hi u (Finset.mem_filter.mp hu).2⟩
    · have he : finiteBBlock d t f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      rw [he]
      exact correctable_empty
  · intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hf := (Finset.mem_filter.mp hv).2.2
    have hg := (Finset.mem_filter.mp hw).2.2
    exact hfg (hf.symm.trans hg)
  · intro f _ g _ hfg u hu v hv hadj
    exact B_separated d t hfg (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (graph_lip P.graph hG x hadj)

theorem graph_A_blocks_separated (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x : I → Fin n) (t : I → ℕ) {f g : I → ZMod 2} (hfg : f ≠ g)
    {u v : Fin n}
    (hu : u ∈ finiteABlock (fun i v => G.dist (x i) v) t f)
    (hv : v ∈ finiteABlock (fun i v => G.dist (x i) v) t g) : ¬ G.Adj u v := by
  classical
  intro hadj
  exact A_separated _ t hfg (Finset.mem_filter.mp hu).2
    (Finset.mem_filter.mp hv).2 (graph_lip G hG x hadj)

theorem graph_B_blocks_separated (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x : I → Fin n) (t : I → ℕ) {f g : I → ZMod 2} (hfg : f ≠ g)
    {u v : Fin n}
    (hu : u ∈ finiteBBlock (fun i v => G.dist (x i) v) t f)
    (hv : v ∈ finiteBBlock (fun i v => G.dist (x i) v) t g) : ¬ G.Adj u v := by
  classical
  intro hadj
  exact B_separated _ t hfg (Finset.mem_filter.mp hu).2
    (Finset.mem_filter.mp hv).2 (graph_lip G hG x hadj)

theorem graph_A_block_ball (G : SimpleGraph (Fin n))
    (x : I → Fin n) (t : I → ℕ)
    (cover : ∀ v, ∃ i, G.dist (x i) v < t i)
    {f : I → ZMod 2}
    (hne : (finiteABlock (fun i v => G.dist (x i) v) t f).Nonempty) :
    ∃ i, finiteABlock (fun i v => G.dist (x i) v) t f ⊆ ball G (x i) (t i) := by
  classical
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, hi⟩ := A_block_ball _ t cover (Finset.mem_filter.mp hv).2
  refine ⟨i, ?_⟩
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi u (Finset.mem_filter.mp hu).2⟩

theorem graph_B_block_ball (G : SimpleGraph (Fin n))
    (x : I → Fin n) (t : I → ℕ)
    (cover : ∀ v, ∃ i, G.dist (x i) v < t i)
    {f : I → ZMod 2}
    (hne : (finiteBBlock (fun i v => G.dist (x i) v) t f).Nonempty) :
    ∃ i, finiteBBlock (fun i v => G.dist (x i) v) t f ⊆ ball G (x i) (t i) := by
  classical
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, hi⟩ := B_block_ball _ t cover (Finset.mem_filter.mp hv).2
  refine ⟨i, ?_⟩
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi u (Finset.mem_filter.mp hu).2⟩

/-- Actual finite regions with the exact ordered junction and correctability
for the graph of the supplied arbitrary generating presentation. -/
theorem localized_correctable_tripartition {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hG : P.graph.Connected)
    (x : I → Fin n) (t : I → ℕ) (_positive : ∀ i, 0 < t i)
    (cover : ∀ v, ∃ i, P.graph.dist (x i) v < t i)
    (hball : ∀ i, C.Correctable (ball P.graph (x i) (t i))) :
    ∃ A B J : Finset (Fin n),
      A = regionA (fun i v => P.graph.dist (x i) v) t ∧
      B = regionB (fun i v => P.graph.dist (x i) v) t ∧
      J = regionJ (fun i v => P.graph.dist (x i) v) t ∧
      A ∪ B ∪ J = Finset.univ ∧
      Disjoint A B ∧ Disjoint A J ∧ Disjoint B J ∧
      C.Correctable A ∧ C.Correctable B := by
  classical
  let d : I → Fin n → ℕ := fun i v => P.graph.dist (x i) v
  refine ⟨regionA d t, regionB d t, regionJ d t, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    regionA_correctable P x t hG cover hball, regionB_correctable P x t hG cover hball⟩
  · ext v
    have hh := (tripartition d t v).1
    simp only [Finset.mem_union, regionA, regionB, regionJ, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    tauto
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (tripartition d t v).2.1 ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (tripartition d t v).2.2.1 ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (tripartition d t v).2.2.2 ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩

end FractionalDimension.LocalizedPartition
