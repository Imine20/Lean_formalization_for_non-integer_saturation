import FractionalDimension.CarrierFineFibers

set_option backward.isDefEq.respectTransparency false

/-!
Concrete licensed coordinate traces for the original carrier graph.
No alternate adjacency or metric is used. Indices of digits are zero based.
-/
namespace FractionalDimension.CarrierGeometry

/-- The wall licensed by a coordinate step is a boundary of both cells.
For a moving step this forces the crossed wall; for a hold either wall is possible. -/
def LicensedWall (a d t : ℕ) : Prop :=
  a ≤ t ∧ t ≤ a + 1 ∧ d ≤ t ∧ t ≤ d + 1

theorem licensedWall_iff (a d t : ℕ) : LicensedWall a d t ↔
    (a = d ∧ (t = a ∨ t = a + 1)) ∨
    (d = a + 1 ∧ t = d) ∨ (a = d + 1 ∧ t = a) := by
  unfold LicensedWall
  omega

/-- Exact adjacency licensing, including simultaneous changes at both walls. -/
theorem adjacent_iff_licensed_walls {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c d : Cell H js.prod) :
    (cellGraph js encode).Adj c d ↔ c ≠ d ∧ ∃ X Y,
      LicensedWall c.x.val d.x.val X ∧ LicensedWall c.y.val d.y.val Y ∧
      ∀ i, encode c.sheet i ≠ encode d.sheet i → GateAt js i X ∨ GateAt js i Y := by
  classical
  constructor
  · rintro ⟨hne, X, Y, hc, hd, hs⟩
    refine ⟨hne, X, Y, ?_, ?_, ?_⟩
    · unfold LicensedWall CornerOf at *; omega
    · unfold LicensedWall CornerOf at *; omega
    · intro i hi
      by_contra hn
      exact hi (hs i (fun hx => hn (Or.inl hx)) (fun hy => hn (Or.inr hy)))
  · rintro ⟨hne, X, Y, hx, hy, hs⟩
    refine ⟨hne, X, Y, ?_, ?_, ?_⟩
    · unfold LicensedWall CornerOf at *; omega
    · unfold LicensedWall CornerOf at *; omega
    · intro i hX hY
      by_contra hi
      exact (hs i hi).elim hX hY

/-- A finite synchronized trace, with identity steps permitted. Every changed
sheet digit must be licensed at that step, by the two concrete walls. -/
structure LicensedTrace {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (n : ℕ) where
  cells : Fin (n + 1) → Cell H js.prod
  wallX : Fin n → ℕ
  wallY : Fin n → ℕ
  licensedX : ∀ k, LicensedWall (cells k.castSucc).x.val (cells k.succ).x.val (wallX k)
  licensedY : ∀ k, LicensedWall (cells k.castSucc).y.val (cells k.succ).y.val (wallY k)
  changes : ∀ k i, encode (cells k.castSucc).sheet i ≠ encode (cells k.succ).sheet i →
    GateAt js i (wallX k) ∨ GateAt js i (wallY k)

/-- Removing identity steps from a licensed trace produces an actual Walk. -/
theorem exists_walk_of_licensed_steps {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (n : ℕ)
    (c : Fin (n + 1) → Cell H js.prod)
    (h : ∀ k : Fin n, c k.castSucc = c k.succ ∨
      (cellGraph js encode).Adj (c k.castSucc) (c k.succ)) :
    ∃ p : (cellGraph js encode).Walk (c 0) (c (Fin.last n)), p.length ≤ n := by
  induction n with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n ih =>
    let c' : Fin (n + 1) → Cell H js.prod := fun k => c k.castSucc
    obtain ⟨p, hp⟩ := ih c' (fun k => h k.castSucc)
    have hl := h (Fin.last n)
    rcases hl with heq | hadj
    · exact ⟨p.copy rfl heq, by simpa using Nat.le_step hp⟩
    · exact ⟨p.concat hadj, by simp only [SimpleGraph.Walk.length_concat]; omega⟩

theorem LicensedTrace.exists_walk {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {n : ℕ} (T : LicensedTrace encode n) :
    ∃ p : (cellGraph js encode).Walk (T.cells 0) (T.cells (Fin.last n)), p.length ≤ n := by
  classical
  apply exists_walk_of_licensed_steps encode n T.cells
  intro k
  by_cases heq : T.cells k.castSucc = T.cells k.succ
  · exact Or.inl heq
  · exact Or.inr ((adjacent_iff_licensed_walls encode _ _).mpr
      ⟨heq, T.wallX k, T.wallY k, T.licensedX k, T.licensedY k, T.changes k⟩)

/-- Every differing digit is available on an internal wall crossed by a
monotone horizontal coordinate word. This is a concrete arithmetic condition. -/
def CrossedDigits {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g target : H) (a r : ℕ) : Prop :=
  ∀ i, encode g i ≠ encode target i →
    ∃ t, a < t ∧ t ≤ a + r ∧ GateAt js i t

/-- Monotone paths can set every licensed digit while advancing. The vertical
coordinate may advance any number s ≤ r, without additional steps. -/
theorem exists_monotone_licensed_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g target : H) (a y r s : ℕ)
    (hx : a + r < js.prod) (hy : y + s < js.prod) (hs : s ≤ r)
    (hd : CrossedDigits encode g target a r) :
    ∃ p : (cellGraph js encode).Walk
      ⟨g, ⟨a, by omega⟩, ⟨y, by omega⟩⟩ ⟨target, ⟨a+r, hx⟩, ⟨y+s, hy⟩⟩,
      p.length = r := by
  classical
  induction r generalizing target s with
  | zero =>
    have hgt : g = target := by
      apply encode.injective
      funext i
      by_contra hn
      obtain ⟨t, ht, ht', _⟩ := hd i hn
      omega
    have hsz : s = 0 := by omega
    subst target
    subst s
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ r ih =>
    let mid : H := encode.symm (fun i =>
      if GateAt js i (a + r + 1) then encode g i else encode target i)
    have hm (i : Fin js.length) : encode mid i =
        if GateAt js i (a+r+1) then encode g i else encode target i := by
      simp [mid]
    have hmid : CrossedDigits encode g mid a r := by
      intro i hi
      have hn : ¬ GateAt js i (a+r+1) := by
        intro hgate
        exact hi (by rw [hm, if_pos hgate])
      have hdiff : encode g i ≠ encode target i := by
        simpa only [hm, if_neg hn] using hi
      obtain ⟨t, ht, ht', hgate⟩ := hd i hdiff
      refine ⟨t, ht, ?_, hgate⟩
      have hne : t ≠ a+r+1 := by intro he; apply hn; simpa [he] using hgate
      omega
    obtain ⟨p, hp⟩ := ih mid (min s r) (by omega) (by omega) (Nat.min_le_right _ _) hmid
    have hadj : (cellGraph js encode).Adj
        (⟨mid, ⟨a+r, by omega⟩, ⟨y+min s r, by omega⟩⟩ : Cell H js.prod)
        ⟨target, ⟨a+(r+1), hx⟩, ⟨y+s, hy⟩⟩ := by
      apply (adjacent_iff_licensed_walls encode _ _).mpr
      refine ⟨?_, a+r+1, y+s, ?_, ?_, ?_⟩
      · intro he
        have he' := congrArg (fun c : Cell H js.prod => c.x.val) he
        dsimp at he'
        omega
      · dsimp [LicensedWall]; omega
      · dsimp [LicensedWall]; omega
      · intro i hi
        left
        by_contra hn
        exact hi (by simp only [hm, if_neg hn])
    exact ⟨p.concat hadj, by simp [hp]⟩

/-- These paths have exact distance, since the horizontal displacement already
forces r steps in the original cell-intersection graph. -/
theorem monotone_licensed_distance {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g target : H) (a y r s : ℕ)
    (hx : a + r < js.prod) (hy : y + s < js.prod) (hs : s ≤ r)
    (hd : CrossedDigits encode g target a r) :
    (cellGraph js encode).dist
      ⟨g, ⟨a, by omega⟩, ⟨y, by omega⟩⟩ ⟨target, ⟨a+r, hx⟩, ⟨y+s, hy⟩⟩ = r := by
  obtain ⟨p, hp⟩ := exists_monotone_licensed_walk encode g target a y r s hx hy hs hd
  have hu := SimpleGraph.dist_le p
  have hl := reachable_distance_coordinate_bound (show (cellGraph js encode).Reachable _ _ from ⟨p⟩)
  dsimp [CoordinateBound] at hl
  omega



/-- Every interval of length 2q crosses a wall divisible by q but not jq.
The left endpoint is excluded: the license is an actual crossing, not a hold. -/
theorem exists_forward_gate_arithmetic (q j a : ℕ) (hq : 0 < q) (hj : 3 ≤ j) :
    ∃ t, a < t ∧ t ≤ a + 2*q ∧ q ∣ t ∧ ¬ j*q ∣ t := by
  let k := a / q + 1
  have hlo : a < k*q := by
    have hh := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (a/q))
    simpa [k] using hh
  have hhi : k*q ≤ a+q := by
    have hh := Nat.div_mul_le_self a q
    dsimp [k]
    nlinarith
  by_cases hd : j ∣ k
  · have hn : ¬ j ∣ k+1 := by
      intro he
      have hh := Nat.dvd_sub he hd
      have h1 : j ∣ 1 := by simpa using hh
      have := Nat.le_of_dvd (by norm_num : 0 < 1) h1
      omega
    refine ⟨(k+1)*q, by nlinarith, by nlinarith, ?_, ?_⟩
    · exact ⟨k+1, by ring⟩
    · intro hh
      exact hn ((Nat.mul_dvd_mul_iff_right hq).mp hh)
  · refine ⟨k*q, hlo, by omega, ?_, ?_⟩
    · exact ⟨k, by ring⟩
    · intro hh
      exact hd ((Nat.mul_dvd_mul_iff_right hq).mp hh)

/-- A sufficiently long concrete coordinate interval crosses every specified
order. Its endpoints can be the extrema of a coordinate word. -/
theorem exists_gate_in_interval (S : SubdivisionData) (i : Fin S.ratios.length)
    (a r : ℕ) (hspan : 2 * suffixScale S.ratios (i.val+1) ≤ r) :
    ∃ t, a < t ∧ t ≤ a+r ∧ GateAt S.ratios i t := by
  obtain ⟨t, ht, htr, hq, hnot⟩ := exists_forward_gate_arithmetic
    (suffixScale S.ratios (i.val+1)) S.ratios[i.val] a
    (S.suffixScale_pos _) (S.three_le _ (List.getElem_mem i.isLt))
  exact ⟨t, ht, by omega, hq, by simpa only [suffixScale_factor] using hnot⟩

/-- A concrete sheet with arbitrary fine digits and the root's coarse prefix. -/
noncomputable def fineSheet {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (k : ℕ)
    (digits : fineIndices js k → Fin b) : H :=
  encode.symm (fun i => if hi : i ∈ fineIndices js k then digits ⟨i, hi⟩ else encode g i)

@[simp] theorem encode_fineSheet {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (k : ℕ)
    (digits : fineIndices js k → Fin b) (i : Fin js.length) :
    encode (fineSheet encode g k digits) i =
      if hi : i ∈ fineIndices js k then digits ⟨i, hi⟩ else encode g i := by
  simp [fineSheet]

theorem fineSheet_injective {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (k : ℕ) :
    Function.Injective (fineSheet encode g k) := by
  classical
  intro d e he
  funext i
  have hh := congrArg (fun h => encode h i.val) he
  simpa only [encode_fineSheet, dif_pos i.property] using hh

theorem fineSheet_crossedDigits {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (g : H) (k a r : ℕ) (digits : fineIndices S.ratios k → Fin b)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    CrossedDigits encode g (fineSheet encode g k digits) a r := by
  classical
  intro i hi
  have hmem : i ∈ fineIndices S.ratios k := by
    by_contra hn
    exact hi (by simp [hn])
  have hki := (mem_fineIndices _ _ _).mp hmem
  have hle : suffixScale S.ratios (i.val+1) ≤ suffixScale S.ratios k :=
    Nat.le_of_dvd (S.suffixScale_pos k) (suffixScale_dvd (by omega))
  exact exists_gate_in_interval S i a r (by omega)

/-- An injection of all free fine suffixes and r+1 independent vertical
choices into an exact sphere of the ACTUAL graph. -/
noncomputable def fineSphereInjection {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (g : H) (k a y r : ℕ) (hx : a+r < S.length) (hy : y+r < S.length)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    ((fineIndices S.ratios k → Fin b) × Fin (r+1)) ↪
      {c : Cell H S.length // (cellGraph S.ratios encode).dist
        ⟨g, ⟨a, by change a < S.length; omega⟩, ⟨y, by change y < S.length; omega⟩⟩ c = r} where
  toFun z := ⟨⟨fineSheet encode g k z.1, ⟨a+r, hx⟩, ⟨y+z.2.val, by omega⟩⟩,
    monotone_licensed_distance encode g _ a y r z.2.val hx (by change y + z.2.val < S.length; have := z.2.isLt; omega)
      (by have := z.2.isLt; omega) (fineSheet_crossedDigits S encode g k a r z.1 hspan)⟩
  inj' := by
    intro z w he
    have hcell := congrArg Subtype.val he
    have hsheet := congrArg Cell.sheet hcell
    have hy' := congrArg (fun c : Cell H S.length => c.y.val) hcell
    apply Prod.ext
    · exact fineSheet_injective encode g k hsheet
    · apply Fin.ext
      dsimp at hy'
      omega

/-- Exact lower-sphere count with the manuscript's r+1 choices and free fine
suffixes. Only explicit subdivision and interval arithmetic are hypotheses. -/
theorem fineSphere_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (g : H) (k a y r : ℕ) (hx : a+r < S.length) (hy : y+r < S.length)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    b ^ (S.ratios.length-k) * (r+1) ≤
      Fintype.card {c : Cell H S.length // (cellGraph S.ratios encode).dist
        ⟨g, ⟨a, by change a < S.length; omega⟩, ⟨y, by change y < S.length; omega⟩⟩ c = r} := by
  classical
  have hh := Fintype.card_le_of_injective _ (fineSphereInjection S encode g k a y r hx hy hspan).injective
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, fineIndices_card] using hh



/-- Relax only the endpoint's fine sheet digits; retain its actual coordinates.
The competitor is always an actual walk in the original graph. -/
def PrefixEndpointLength {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k n : ℕ) : Prop :=
  ∃ sheet : H, SamePrefix encode sheet d.sheet k ∧
    ∃ p : (cellGraph S.ratios encode).Walk c ⟨sheet, d.x, d.y⟩, p.length = n

theorem exists_prefixEndpointLength {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k : ℕ) :
    ∃ n, PrefixEndpointLength S encode c d k n := by
  obtain ⟨p⟩ := cellGraph_preconnected S encode c d
  exact ⟨p.length, d.sheet, (fun _ _ => rfl), p, rfl⟩

/-- A concrete coarse relaxation, defined by minimizing actual walk lengths.
Identification with the manuscript's affine-extrema minimization is not assumed. -/
noncomputable def coarseDistance {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_prefixEndpointLength S encode c d k)

theorem coarseDistance_optimizer {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k : ℕ) :
    PrefixEndpointLength S encode c d k (coarseDistance S encode c d k) := by
  classical
  exact Nat.find_spec (exists_prefixEndpointLength S encode c d k)

theorem coarseDistance_le_of_walk {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k n : ℕ)
    (hn : PrefixEndpointLength S encode c d k n) : coarseDistance S encode c d k ≤ n := by
  classical
  exact Nat.find_min' (exists_prefixEndpointLength S encode c d k) hn

/-- Additive fine-digit correction for the actual coarse endpoint relaxation.
The copied return walks give the stronger constant 3 in place of 6. -/
theorem coarseDistance_correction {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k : ℕ) :
    coarseDistance S encode c d k ≤ (cellGraph S.ratios encode).dist c d ∧
    (cellGraph S.ratios encode).dist c d ≤
      coarseDistance S encode c d k + 3 * suffixScale S.ratios k := by
  constructor
  · obtain ⟨p, hp⟩ := (cellGraph_preconnected S encode c d).exists_walk_length_eq_dist
    exact coarseDistance_le_of_walk S encode c d k _ ⟨d.sheet, (fun _ _ => rfl), p, hp⟩
  · obtain ⟨sheet, hprefix, p, hp⟩ := coarseDistance_optimizer S encode c d k
    obtain ⟨q, hq⟩ := exists_same_prefix_sheet_walk S encode
      (⟨sheet, d.x, d.y⟩ : Cell H S.length) d.sheet k hprefix
    have hde : (⟨d.sheet, d.x, d.y⟩ : Cell H S.length) = d := by cases d; rfl
    have hh := SimpleGraph.dist_le ((p.append q).copy rfl hde)
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append] at hh
    omega

/-- At the manuscript cutoff, a coarse optimizer is already at least r/2. -/
theorem coarseDistance_large_at_cutoff {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k r : ℕ)
    (hr : (cellGraph S.ratios encode).dist c d = r)
    (hcut : 128 * suffixScale S.ratios k ≤ r) :
    r ≤ 2 * coarseDistance S encode c d k := by
  have hh := (coarseDistance_correction S encode c d k).2
  omega

/-- The exact arithmetic expression proposed for one extremal coordinate word.
Minimality for all licensed words is a separate, still required theorem. -/
def axisLength (a b start finish hminus hplus : ℕ) : ℕ :=
  2*(b-a) - coordinateGap finish start + hminus + hplus

/-- The collapsed span records the two distinct exterior licenses separately. -/
theorem axisLength_collapsed_two_holds (a : ℕ) : axisLength a a a a 1 1 = 2 := by
  simp [axisLength, coordinateGap]

/-- Large proposed axis lengths force a large visited span even when both
exterior holds are present. This is arithmetic, not an assumed normal form. -/
theorem axisLength_forces_span (a b start finish hm hp r : ℕ)
    (hm1 : hm ≤ 1) (hp1 : hp ≤ 1) (hr : 128 ≤ r)
    (hl : r ≤ 2 * axisLength a b start finish hm hp) : r ≤ 8*(b-a) := by
  unfold axisLength at hl
  omega

/-- A long coordinate span at the cutoff internally crosses EVERY fine order.
No endpoint hold or extra step is needed for these licenses. -/
theorem long_span_crosses_fine_orders (S : SubdivisionData) (k a span r : ℕ)
    (hcut : 128 * suffixScale S.ratios k ≤ r) (hspan : r ≤ 8*span)
    (i : Fin S.ratios.length) (hi : k ≤ i.val) :
    ∃ t, a < t ∧ t ≤ a+span ∧ GateAt S.ratios i t := by
  have hle : suffixScale S.ratios (i.val+1) ≤ suffixScale S.ratios k :=
    Nat.le_of_dvd (S.suffixScale_pos k) (suffixScale_dvd (by omega))
  exact exists_gate_in_interval S i a span (by omega)



/-- One axis of a synchronized trace, retaining its wall assignment. -/
structure CoordinateWord (n : ℕ) where
  cells : Fin (n+1) → ℕ
  walls : Fin n → ℕ
  licensed : ∀ k, LicensedWall (cells k.castSucc) (cells k.succ) (walls k)

def LicensedTrace.xWord {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {n : ℕ} (T : LicensedTrace encode n) :
    CoordinateWord n := ⟨fun k => (T.cells k).x.val, T.wallX, T.licensedX⟩

def LicensedTrace.yWord {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {n : ℕ} (T : LicensedTrace encode n) :
    CoordinateWord n := ⟨fun k => (T.cells k).y.val, T.wallY, T.licensedY⟩

/-- In a collapsed span every step is a hold licensing just one of its walls. -/
theorem CoordinateWord.collapsed_wall {n : ℕ} (W : CoordinateWord n) (a : ℕ)
    (hc : ∀ k, W.cells k = a) (k : Fin n) : W.walls k = a ∨ W.walls k = a+1 := by
  have hh := W.licensed k
  rw [hc, hc] at hh
  unfold LicensedWall at hh
  omega

/-- Two different exterior walls cannot be licensed by a single held axis
step, even if another coordinate moves at that synchronized step. -/
theorem CoordinateWord.two_exterior_walls_lower {n : ℕ} (W : CoordinateWord n) (a : ℕ)
    (hminus : ∃ k, W.walls k = a) (hplus : ∃ k, W.walls k = a+1) : 2 ≤ n := by
  obtain ⟨i, hi⟩ := hminus
  obtain ⟨j, hj⟩ := hplus
  have hne : i ≠ j := by intro he; subst j; omega
  have hv : i.val ≠ j.val := fun he => hne (Fin.ext he)
  have := i.isLt
  have := j.isLt
  omega

/-- Two holds attain the lower bound for a collapsed span with both licenses. -/
def collapsedTwoHolds (a : ℕ) : CoordinateWord 2 where
  cells := fun _ => a
  walls := fun k => a + k.val
  licensed := by
    intro k
    have := k.isLt
    dsimp [LicensedWall]
    omega

theorem collapsedTwoHolds_spec (a : ℕ) :
    (∀ k, (collapsedTwoHolds a).cells k = a) ∧
    (∃ k, (collapsedTwoHolds a).walls k = a) ∧
    (∃ k, (collapsedTwoHolds a).walls k = a+1) := by
  exact ⟨fun _ => rfl, ⟨0, by simp [collapsedTwoHolds]⟩, ⟨1, by simp [collapsedTwoHolds]⟩⟩

/-- The lower-sphere injection in the stated radius range, based at the
original bottom-left cell. No asymptotic growth statement is assumed. -/
theorem fineSphere_origin_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (g : H) (k r : ℕ) (_hr : 2 ≤ r) (hhalf : r ≤ (S.length-1)/2)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    b ^ (S.ratios.length-k) * (r+1) ≤
      Fintype.card {c : Cell H S.length // (cellGraph S.ratios encode).dist
        ⟨g, ⟨0, S.length_pos⟩, ⟨0, S.length_pos⟩⟩ c = r} := by
  have hL := S.length_pos
  have hx : 0+r < S.length := by omega
  exact fineSphere_card_lower S encode g k 0 0 r hx hx hspan

/-- Specialization to the copied balanced floor-increment subdivision recipe.
The sheet type and its encoding remain exactly the supplied originals. -/
theorem balanced_fineSphere_origin_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta : ℝ) (m : ℕ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi)
    (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (g : H) (k r : ℕ) (hr : 2 ≤ r)
    (hhalf : r ≤ ((balancedRatios lo hi theta m).prod-1)/2)
    (hspan : 2 * suffixScale (balancedRatios lo hi theta m) k ≤ r) :
    b ^ ((balancedRatios lo hi theta m).length-k) * (r+1) ≤
      Fintype.card {c : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist
          ⟨g, ⟨0, (balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi).length_pos⟩,
            ⟨0, (balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi).length_pos⟩⟩ c = r} := by
  exact fineSphere_origin_card_lower
    (balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi) encode g k r hr hhalf hspan



/-- Coordinate reflection in the original square. -/
def flipCoordinate {L : ℕ} (flip : Bool) (x : Fin L) : Fin L :=
  if flip then ⟨L-1-x.val, by have := x.isLt; omega⟩ else x

def flipWall (L : ℕ) (flip : Bool) (t : ℕ) : ℕ := if flip then L-t else t

def orientCell {H : Type*} {L : ℕ} (fx fy : Bool) (c : Cell H L) : Cell H L :=
  ⟨c.sheet, flipCoordinate fx c.x, flipCoordinate fy c.y⟩

@[simp] theorem flipCoordinate_invol {L : ℕ} (f : Bool) (x : Fin L) :
    flipCoordinate f (flipCoordinate f x) = x := by
  apply Fin.ext
  have := x.isLt
  cases f <;> dsimp [flipCoordinate]; omega

@[simp] theorem orientCell_invol {H : Type*} {L : ℕ} (fx fy : Bool) (c : Cell H L) :
    orientCell fx fy (orientCell fx fy c) = c := by
  cases c
  simp [orientCell]

theorem dvd_complement_iff {d L t : ℕ} (hd : d ∣ L) (ht : t ≤ L) :
    d ∣ L-t ↔ d ∣ t := by
  constructor
  · intro h
    have hh := Nat.dvd_sub hd h
    simpa only [Nat.sub_sub_self ht] using hh
  · exact Nat.dvd_sub hd

theorem gateAt_flipWall_iff (S : SubdivisionData) (i : Fin S.ratios.length)
    (f : Bool) (t : ℕ) (ht : t ≤ S.length) :
    GateAt S.ratios i (flipWall S.length f t) ↔ GateAt S.ratios i t := by
  cases f
  · rfl
  · have hparent : suffixScale S.ratios i.val ∣ S.length :=
      suffixScale_dvd (Nat.zero_le _)
    have hchild : suffixScale S.ratios (i.val+1) ∣ S.length :=
      suffixScale_dvd (Nat.zero_le _)
    simp only [flipWall, ↓reduceIte, GateAt,
      dvd_complement_iff hchild ht, dvd_complement_iff hparent ht]

theorem licensedWall_flip {L : ℕ} (f : Bool) (a d : Fin L) (t : ℕ)
    (h : LicensedWall a.val d.val t) :
    LicensedWall (flipCoordinate f a).val (flipCoordinate f d).val (flipWall L f t) := by
  have ha := a.isLt
  have hd := d.isLt
  cases f <;> dsimp [flipCoordinate, flipWall, LicensedWall] at * <;> omega

/-- Reflections are homomorphisms of the actual graph: gate orders are
preserved by t ↦ L-t since every gate spacing divides L. -/
def orientHom {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (fx fy : Bool) :
    (cellGraph S.ratios encode) →g (cellGraph S.ratios encode) where
  toFun := orientCell fx fy
  map_rel' := by
    intro c d h
    obtain ⟨hne, X, Y, hx, hy, hdigits⟩ := (adjacent_iff_licensed_walls encode c d).mp h
    apply (adjacent_iff_licensed_walls encode _ _).mpr
    have hX : X ≤ S.length := by
      have := c.x.isLt
      dsimp [LicensedWall, SubdivisionData.length] at *
      omega
    have hY : Y ≤ S.length := by
      have := c.y.isLt
      dsimp [LicensedWall, SubdivisionData.length] at *
      omega
    refine ⟨?_, flipWall S.length fx X, flipWall S.length fy Y,
      licensedWall_flip fx c.x d.x X hx, licensedWall_flip fy c.y d.y Y hy, ?_⟩
    · intro he
      have hh := congrArg (orientCell fx fy) he
      exact hne (by simpa only [orientCell_invol] using hh)
    · intro i hi
      rcases hdigits i hi with hiX | hiY
      · exact Or.inl ((gateAt_flipWall_iff S i fx X hX).mpr hiX)
      · exact Or.inr ((gateAt_flipWall_iff S i fy Y hY).mpr hiY)

theorem orient_distance_le {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (fx fy : Bool) (c d : Cell H S.length) :
    (cellGraph S.ratios encode).dist (orientCell fx fy c) (orientCell fx fy d) ≤
      (cellGraph S.ratios encode).dist c d := by
  obtain ⟨p, hp⟩ := (cellGraph_preconnected S encode c d).exists_walk_length_eq_dist
  have hh := SimpleGraph.dist_le (p.map (orientHom S encode fx fy))
  change (cellGraph S.ratios encode).dist (orientCell fx fy c) (orientCell fx fy d) ≤
    (p.map (orientHom S encode fx fy)).length at hh
  simpa only [SimpleGraph.Walk.length_map, hp] using hh

/-- Exact reflection invariance, not a quasi-isometric comparison. -/
theorem orient_distance {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (fx fy : Bool) (c d : Cell H S.length) :
    (cellGraph S.ratios encode).dist (orientCell fx fy c) (orientCell fx fy d) =
      (cellGraph S.ratios encode).dist c d := by
  apply Nat.le_antisymm (orient_distance_le S encode fx fy c d)
  have hh := orient_distance_le S encode fx fy (orientCell fx fy c) (orientCell fx fy d)
  simpa only [orientCell_invol] using hh

/-- At radii at most half the side, one of the two orientations always
provides room for r forward moves, at every root coordinate. -/
theorem exists_flip_room {L : ℕ} (x : Fin L) (r : ℕ) (hr : r ≤ (L-1)/2) :
    ∃ f : Bool, (flipCoordinate f x).val+r < L := by
  by_cases hh : x.val+r < L
  · exact ⟨false, hh⟩
  · refine ⟨true, ?_⟩
    have := x.isLt
    dsimp [flipCoordinate]
    omega



/-- Reflection transports exact spheres bijectively. -/
def sphereOrientationEquiv {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (fx fy : Bool) (c : Cell H S.length) (r : ℕ) :
    {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} ≃
    {d : Cell H S.length // (cellGraph S.ratios encode).dist (orientCell fx fy c) d = r} where
  toFun d := ⟨orientCell fx fy d.val, by rw [orient_distance]; exact d.property⟩
  invFun d := ⟨orientCell fx fy d.val, by
    have hh := orient_distance S encode fx fy (orientCell fx fy c) d.val
    simpa only [orientCell_invol, d.property] using hh⟩
  left_inv d := by apply Subtype.ext; exact orientCell_invol fx fy d.val
  right_inv d := by apply Subtype.ext; exact orientCell_invol fx fy d.val

/-- Uniform lower bound at every original cell, with arbitrary free fine
suffixes and exactly r+1 transverse choices. -/
theorem fineSphere_every_root_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (k r : ℕ) (hhalf : r ≤ (S.length-1)/2)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    b ^ (S.ratios.length-k) * (r+1) ≤
      Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} := by
  classical
  obtain ⟨fx, hx⟩ := exists_flip_room c.x r hhalf
  obtain ⟨fy, hy⟩ := exists_flip_room c.y r hhalf
  have hh := fineSphere_card_lower S encode c.sheet k
    (flipCoordinate fx c.x).val (flipCoordinate fy c.y).val r hx hy hspan
  have hcard := Fintype.card_congr (sphereOrientationEquiv S encode fx fy c r)
  rw [hcard]
  exact hh

/-- The actual every-root injection, after choosing the two favorable
coordinate orientations. Its domain retains independent fine suffixes. -/
theorem exists_fineSphere_every_root_injection {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (k r : ℕ) (hhalf : r ≤ (S.length-1)/2)
    (hspan : 2 * suffixScale S.ratios k ≤ r) :
    Nonempty (((fineIndices S.ratios k → Fin b) × Fin (r+1)) ↪
      {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r}) := by
  obtain ⟨fx, hx⟩ := exists_flip_room c.x r hhalf
  obtain ⟨fy, hy⟩ := exists_flip_room c.y r hhalf
  let I := fineSphereInjection S encode c.sheet k
    (flipCoordinate fx c.x).val (flipCoordinate fy c.y).val r hx hy hspan
  exact ⟨I.trans (sphereOrientationEquiv S encode fx fy c r).symm.toEmbedding⟩



/-- Uniform specialization to the copied balanced floor-increment recipe. -/
theorem balanced_fineSphere_every_root_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta : ℝ) (m : ℕ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi)
    (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (c : Cell H (balancedRatios lo hi theta m).prod) (k r : ℕ)
    (hhalf : r ≤ ((balancedRatios lo hi theta m).prod-1)/2)
    (hspan : 2 * suffixScale (balancedRatios lo hi theta m) k ≤ r) :
    b ^ ((balancedRatios lo hi theta m).length-k) * (r+1) ≤
      Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} := by
  exact fineSphere_every_root_card_lower
    (balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi) encode c k r hhalf hspan


theorem CoordinateWord.side_constant_of_unlicensed {n : ℕ} (W : CoordinateWord n) (t : ℕ)
    (hn : ∀ k, W.walls k ≠ t) : ∀ k, (W.cells k < t ↔ W.cells 0 < t) := by
  apply Fin.induction
  · rfl
  · intro k ih
    have hl := W.licensed k
    have hne := hn k
    have hh : W.cells k.succ < t ↔ W.cells k.castSucc < t := by
      unfold LicensedWall at hl
      omega
    exact hh.trans ih

/-- Visiting both sides of an internal wall forces an assigned crossing of
that very wall, in every licensed coordinate word. -/
theorem CoordinateWord.internal_wall_visited {n : ℕ} (W : CoordinateWord n)
    (a b t : ℕ) (ha : ∃ k, W.cells k = a) (hb : ∃ k, W.cells k = b)
    (hat : a < t) (htb : t ≤ b) : ∃ k, W.walls k = t := by
  classical
  by_contra hn
  have hnone : ∀ k, W.walls k ≠ t := by simpa only [not_exists] using hn
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hsi := W.side_constant_of_unlicensed t hnone i
  have hsj := W.side_constant_of_unlicensed t hnone j
  rw [hi] at hsi
  rw [hj] at hsj
  omega

/-- Licensing a lower exterior wall forces a hold at the lower extreme. -/
theorem CoordinateWord.lower_exterior_hold {n : ℕ} (W : CoordinateWord n) (a : ℕ)
    (ha : ∀ j, a ≤ W.cells j) (k : Fin n) (hk : W.walls k = a) :
    W.cells k.castSucc = a ∧ W.cells k.succ = a := by
  have hl := W.licensed k
  have h0 := ha k.castSucc
  have h1 := ha k.succ
  unfold LicensedWall at hl
  omega

/-- Licensing an upper exterior wall forces a hold at the upper extreme. -/
theorem CoordinateWord.upper_exterior_hold {n : ℕ} (W : CoordinateWord n) (b : ℕ)
    (hb : ∀ j, W.cells j ≤ b) (k : Fin n) (hk : W.walls k = b+1) :
    W.cells k.castSucc = b ∧ W.cells k.succ = b := by
  have hl := W.licensed k
  have h0 := hb k.castSucc
  have h1 := hb k.succ
  unfold LicensedWall at hl
  omega

end FractionalDimension.CarrierGeometry
