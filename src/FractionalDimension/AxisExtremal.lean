import FractionalDimension.SphereNormalForm

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.CarrierGeometry

/-- A concrete finite axis path. Each step retains its licensed wall. -/
inductive AxisPath : ℕ → ℕ → Type
  | nil (x : ℕ) : AxisPath x x
  | snoc {s x : ℕ} (p : AxisPath s x) (y t : ℕ)
      (license : LicensedWall x y t) : AxisPath s y

namespace AxisPath

noncomputable def length {s x : ℕ} : AxisPath s x → ℕ
  | .nil _ => 0
  | .snoc p _ _ _ => p.length + 1

noncomputable def low : {s x : ℕ} → AxisPath s x → ℕ
  | _, _, .nil z => z
  | _, _, .snoc p y _ _ => min p.low y

noncomputable def high : {s x : ℕ} → AxisPath s x → ℕ
  | _, _, .nil z => z
  | _, _, .snoc p y _ _ => max p.high y

noncomputable def holds {s x : ℕ} : AxisPath s x → ℕ
  | .nil _ => 0
  | .snoc (x := x) p y _ _ => p.holds + if x = y then 1 else 0

noncomputable def Visits : {s x : ℕ} → AxisPath s x → ℕ → Prop
  | _, _, .nil x, z => z = x
  | _, _, .snoc p y _ _, z => p.Visits z ∨ z = y

noncomputable def Licenses {s x : ℕ} : AxisPath s x → ℕ → Prop
  | .nil _, _ => False
  | .snoc p _ t _, z => p.Licenses z ∨ z = t

theorem bounds {s x : ℕ} (p : AxisPath s x) :
    p.low ≤ s ∧ s ≤ p.high ∧ p.low ≤ x ∧ x ≤ p.high := by
  induction p with
  | nil => simp [low, high]
  | snoc p y t hl ih => simp only [low, high]; omega

theorem visits_bounds {s x z : ℕ} (p : AxisPath s x) (hz : p.Visits z) :
    p.low ≤ z ∧ z ≤ p.high := by
  induction p with
  | nil => simp only [Visits] at hz; subst z; simp [low, high]
  | snoc p y t hl ih =>
    simp only [Visits] at hz
    rcases hz with hz | rfl
    · have := ih hz; simp only [low, high]; omega
    · simp [low, high]

theorem visits_low_high {s x : ℕ} (p : AxisPath s x) :
    p.Visits p.low ∧ p.Visits p.high := by
  induction p with
  | nil => simp [Visits, low, high]
  | snoc p y t hl ih =>
    simp only [low, high, Visits]
    constructor
    · by_cases h : p.low ≤ y
      · exact Or.inl (by simpa [min_eq_left h] using ih.1)
      · exact Or.inr (min_eq_right (by omega))
    · by_cases h : y ≤ p.high
      · exact Or.inl (by simpa [max_eq_left h] using ih.2)
      · exact Or.inr (max_eq_right (by omega))

/-- Travel through both actual extremes consumes moving steps. Holds cannot
pay any part of this variation bound. -/
theorem travel_lower {s x : ℕ} (p : AxisPath s x) :
    2 * (p.high - p.low) - coordinateGap x s + p.holds ≤ p.length := by
  induction p with
  | nil => simp [high, low, holds, length, coordinateGap]
  | @snoc x p y t hl ih =>
    have hb := p.bounds
    simp only [high, low, holds, length]
    unfold LicensedWall at hl
    unfold coordinateGap at *
    split_ifs <;> omega

theorem visits_endpoints {s x : ℕ} (p : AxisPath s x) : p.Visits s ∧ p.Visits x := by
  induction p with
  | nil => simp [Visits]
  | snoc p y t hl ih =>
    constructor
    · simpa only [Visits] using (Or.inl ih.1 : p.Visits s ∨ s = y)
    · simpa only [Visits] using (Or.inr rfl : p.Visits y ∨ y = y)

/-- A license supplied specifically by a held step. -/
noncomputable def HeldWall {s x : ℕ} : AxisPath s x → ℕ → Prop
  | .nil _, _ => False
  | .snoc (x := x) p y t _, z => p.HeldWall z ∨ (x = y ∧ z = t)

theorem held_one {s x t : ℕ} (p : AxisPath s x) (h : p.HeldWall t) :
    1 ≤ p.holds := by
  induction p with
  | nil => exact False.elim h
  | snoc p y w hl ih =>
    simp only [HeldWall] at h
    simp only [holds]
    rcases h with h | ⟨h, _⟩
    · have := ih h; omega
    · simp [h]

theorem held_two {s x u v : ℕ} (p : AxisPath s x) (hne : u ≠ v)
    (hu : p.HeldWall u) (hv : p.HeldWall v) : 2 ≤ p.holds := by
  induction p with
  | nil => exact False.elim hu
  | snoc p y w hl ih =>
    simp only [HeldWall] at hu hv
    simp only [holds]
    rcases hu with hu | ⟨hy, hu⟩ <;> rcases hv with hv | ⟨hy', hv⟩
    · have := ih hu hv; omega
    · have := p.held_one hu; simp [hy']; omega
    · have := p.held_one hv; simp [hy]; omega
    · exact False.elim (hne (hu.trans hv.symm))

theorem exterior_held {s x a b t : ℕ} (p : AxisPath s x)
    (hb : ∀ z, p.Visits z → a ≤ z ∧ z ≤ b)
    (ht : t = a ∨ t = b+1) (h : p.Licenses t) : p.HeldWall t := by
  induction p with
  | nil => exact False.elim h
  | @snoc x p y w hl ih =>
    simp only [Visits] at hb
    simp only [HeldWall]
    have hp : ∀ z, p.Visits z → a ≤ z ∧ z ≤ b :=
      fun z hz => hb z (Or.inl hz)
    simp only [Licenses] at h
    rcases h with h | rfl
    · exact Or.inl (ih hp h)
    · have hx := hp x p.visits_endpoints.2
      have hy := hb y (Or.inr rfl)
      refine Or.inr ⟨?_, rfl⟩
      unfold LicensedWall at hl
      omega

/-- Exact variation lower bound including the two independently required
exterior holds, whether or not the span is collapsed. -/
theorem extremal_lower {s x a b hm hp : ℕ} (p : AxisPath s x)
    (hb : ∀ z, p.Visits z → a ≤ z ∧ z ≤ b)
    (ha : p.Visits a) (hB : p.Visits b) (hm1 : hm ≤ 1) (hp1 : hp ≤ 1)
    (hmreq : hm = 1 → p.Licenses a) (hpreq : hp = 1 → p.Licenses (b+1)) :
    axisLength a b s x hm hp ≤ p.length := by
  have hlo : p.low = a := by
    have := p.visits_bounds ha
    have := hb p.low p.visits_low_high.1
    omega
  have hhi : p.high = b := by
    have := p.visits_bounds hB
    have := hb p.high p.visits_low_high.2
    omega
  have hab : a ≤ b := (hb a ha).2
  have hh : hm + hp ≤ p.holds := by
    by_cases hm0 : hm = 0 <;> by_cases hp0 : hp = 0
    · omega
    · have hh := p.exterior_held hb (Or.inr rfl) (hpreq (by omega))
      have := p.held_one hh; omega
    · have hh := p.exterior_held hb (Or.inl rfl) (hmreq (by omega))
      have := p.held_one hh; omega
    · have hminus := p.exterior_held hb (Or.inl rfl) (hmreq (by omega))
      have hplus := p.exterior_held hb (Or.inr rfl) (hpreq (by omega))
      have := p.held_two (by omega : a ≠ b+1) hminus hplus
      omega
  have htravel := p.travel_lower
  rw [hlo, hhi] at htravel
  unfold axisLength
  omega

noncomputable def append {s x y : ℕ} (p : AxisPath s x) : AxisPath x y → AxisPath s y
  | .nil _ => p
  | .snoc q z t hl => .snoc (p.append q) z t hl

@[simp] theorem length_append {s x y : ℕ} (p : AxisPath s x) (q : AxisPath x y) :
    (p.append q).length = p.length + q.length := by
  induction q with
  | nil => simp [append, length]
  | snoc q z t hl ih => simp [append, length, ih, Nat.add_assoc]

@[simp] theorem visits_append {s x y z : ℕ} (p : AxisPath s x) (q : AxisPath x y) :
    (p.append q).Visits z ↔ p.Visits z ∨ q.Visits z := by
  induction q with
  | nil =>
    simp only [append, Visits]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact p.visits_endpoints.2
  | snoc q w t hl ih => simp only [append, Visits, ih]; tauto

@[simp] theorem licenses_append {s x y z : ℕ} (p : AxisPath s x) (q : AxisPath x y) :
    (p.append q).Licenses z ↔ p.Licenses z ∨ q.Licenses z := by
  induction q with
  | nil => simp [append, Licenses]
  | snoc q w t hl ih => simp only [append, Licenses, ih]; tauto

theorem exists_up (a n : ℕ) : ∃ p : AxisPath a (a+n),
    p.length = n ∧ ∀ z, p.Visits z → a ≤ z ∧ z ≤ a+n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨.nil a, rfl, by intro z hz; rw [Visits.eq_1] at hz; omega⟩
  | succ n ih =>
    obtain ⟨p, hp, hb⟩ := ih
    refine ⟨.snoc p (a+(n+1)) (a+(n+1)) (by unfold LicensedWall; omega), ?_, ?_⟩
    · simp [length, hp]
    · intro z hz
      simp only [Visits] at hz
      rcases hz with hz | rfl
      · have := hb z hz; omega
      · omega

theorem exists_down (a n : ℕ) : ∃ p : AxisPath (a+n) a,
    p.length = n ∧ ∀ z, p.Visits z → a ≤ z ∧ z ≤ a+n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨.nil a, rfl, by intro z hz; rw [Visits.eq_1] at hz; omega⟩
  | succ n ih =>
    obtain ⟨p, hp, hb⟩ := ih
    let q : AxisPath (a+(n+1)) (a+n) :=
      .snoc (.nil _) (a+n) (a+(n+1)) (by unfold LicensedWall; omega)
    refine ⟨q.append p, ?_, ?_⟩
    · simp [length_append, q, length, hp, Nat.add_comm]
    · intro z hz
      rw [visits_append] at hz
      rcases hz with hz | hz
      · dsimp [q] at hz
        simp only [Visits] at hz
        omega
      · have := hb z hz; omega

/-- Explicit monotone segments, including the empty segment. -/
theorem exists_segment (s x : ℕ) : ∃ p : AxisPath s x,
    p.length = coordinateGap x s ∧
    ∀ z, p.Visits z → min s x ≤ z ∧ z ≤ max s x := by
  by_cases h : s ≤ x
  · have he : s+(x-s) = x := by omega
    have hh := exists_up s (x-s)
    rw [he] at hh
    obtain ⟨p, hp, hb⟩ := hh
    exact ⟨p, by unfold coordinateGap; omega, by simpa [min_eq_left h, max_eq_right h] using hb⟩
  · have he : x+(s-x) = s := by omega
    have hh := exists_down x (s-x)
    rw [he] at hh
    obtain ⟨p, hp, hb⟩ := hh
    exact ⟨p, by unfold coordinateGap; omega,
      by simpa [min_eq_right (by omega : x ≤ s), max_eq_left (by omega : x ≤ s)] using hb⟩

/-- At most one endpoint hold for each exterior wall. -/
theorem exists_holds (x t h : ℕ) (hh : h ≤ 1) (ht : t = x ∨ t = x+1) :
    ∃ p : AxisPath x x, p.length = h ∧ (∀ z, p.Visits z → z = x) ∧
      (h = 1 → p.Licenses t) := by
  by_cases h0 : h = 0
  · subst h
    exact ⟨.nil x, rfl, fun _ hz => by simpa only [Visits] using hz, by omega⟩
  · have h1 : h = 1 := by omega
    subst h
    refine ⟨.snoc (.nil x) x t (by unfold LicensedWall; omega), rfl, ?_, ?_⟩
    · intro z hz; simp only [Visits] at hz; omega
    · intro _; exact Or.inr rfl

theorem side_of_no_license {s x t : ℕ} (p : AxisPath s x) (hn : ¬p.Licenses t) :
    ∀ z, p.Visits z → (z < t ↔ s < t) := by
  induction p with
  | nil => intro z hz; simp only [Visits] at hz; subst z; rfl
  | @snoc x p y w hl ih =>
    have hw : w ≠ t := by intro he; exact hn (Or.inr he.symm)
    have hp : ¬p.Licenses t := fun h => hn (Or.inl h)
    have hs := ih hp
    intro z hz
    simp only [Visits] at hz
    rcases hz with hz | rfl
    · exact hs z hz
    · have hx := hs x p.visits_endpoints.2
      unfold LicensedWall at hl
      omega

/-- Every internal wall is licensed on any path visiting both extremes. -/
theorem internal_license {s x a b t : ℕ} (p : AxisPath s x)
    (ha : p.Visits a) (hb : p.Visits b) (hat : a < t) (htb : t ≤ b) :
    p.Licenses t := by
  classical
  by_contra hn
  have h1 := p.side_of_no_license hn a ha
  have h2 := p.side_of_no_license hn b hb
  omega

/-- Concatenate three monotone segments and the two designated boundary holds.
This is an actual finite word construction, not an optimizer hypothesis. -/
theorem exists_via (s x a b u v hu hv : ℕ)
    (hs : a ≤ s ∧ s ≤ b) (hx : a ≤ x ∧ x ≤ b)
    (huB : a ≤ u ∧ u ≤ b) (hvB : a ≤ v ∧ v ≤ b)
    (hu1 : hu ≤ 1) (hv1 : hv ≤ 1)
    (tu tv : ℕ) (htu : tu = u ∨ tu = u+1) (htv : tv = v ∨ tv = v+1) :
    ∃ p : AxisPath s x,
      p.length = coordinateGap u s + coordinateGap v u + coordinateGap x v + hu + hv ∧
      (∀ z, p.Visits z → a ≤ z ∧ z ≤ b) ∧ p.Visits u ∧ p.Visits v ∧
      (hu = 1 → p.Licenses tu) ∧ (hv = 1 → p.Licenses tv) := by
  obtain ⟨p, hp, pb⟩ := exists_segment s u
  obtain ⟨q, hq, qb⟩ := exists_segment u v
  obtain ⟨r, hr, rb⟩ := exists_segment v x
  obtain ⟨h, hh, hb, hl⟩ := exists_holds u tu hu hu1 htu
  obtain ⟨j, hj, jb, jl⟩ := exists_holds v tv hv hv1 htv
  let w := (((p.append h).append q).append j).append r
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [w, length_append, hp, hq, hr, hh, hj]; omega
  · intro z hz
    simp only [w, visits_append] at hz
    rcases hz with (((hz | hz) | hz) | hz) | hz
    · have := pb z hz; omega
    · have := hb z hz; omega
    · have := qb z hz; omega
    · have := jb z hz; omega
    · have := rb z hz; omega
  · simp only [w, visits_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl p.visits_endpoints.2)))
  · simp only [w, visits_append]
    exact Or.inl (Or.inl (Or.inr q.visits_endpoints.2))
  · intro h1
    simp only [w, licenses_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hl h1))))
  · intro h1
    simp only [w, licenses_append]
    exact Or.inl (Or.inr (jl h1))

/-- The shorter visiting order attains the proposed length. The statement
also includes collapsed spans and independently records both exterior walls. -/
theorem extremal_attained (s x a b hm hp : ℕ)
    (hs : a ≤ s ∧ s ≤ b) (hx : a ≤ x ∧ x ≤ b)
    (hm1 : hm ≤ 1) (hp1 : hp ≤ 1) :
    ∃ p : AxisPath s x,
      p.length = axisLength a b s x hm hp ∧
      (∀ z, p.Visits z → a ≤ z ∧ z ≤ b) ∧ p.Visits a ∧ p.Visits b ∧
      (hm = 1 → p.Licenses a) ∧ (hp = 1 → p.Licenses (b+1)) := by
  have hab : a ≤ b := by omega
  by_cases horder : s ≤ x
  · obtain ⟨p, hl, hb, ha, hB, hmreq, hpreq⟩ :=
      exists_via s x a b a b hm hp hs hx ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        hm1 hp1 a (b+1) (Or.inl rfl) (Or.inr rfl)
    refine ⟨p, ?_, hb, ha, hB, hmreq, hpreq⟩
    unfold axisLength coordinateGap at *
    omega
  · obtain ⟨p, hl, hb, hB, ha, hpreq, hmreq⟩ :=
      exists_via s x a b b a hp hm hs hx ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
        hp1 hm1 (b+1) a (Or.inr rfl) (Or.inl rfl)
    refine ⟨p, ?_, hb, ha, hB, hmreq, hpreq⟩
    unfold axisLength coordinateGap at *
    omega

/-- All assigned internal walls come for free; only the two exterior flags
contribute holds. This is the full one-axis minimum, including a=b. -/
theorem exact_minimum (s x a b : ℕ) (walls : Finset ℕ)
    (hs : a ≤ s ∧ s ≤ b) (hx : a ≤ x ∧ x ≤ b)
    (hw : ∀ t ∈ walls, a ≤ t ∧ t ≤ b+1) :
    let hm := if a ∈ walls then 1 else 0
    let hp := if b+1 ∈ walls then 1 else 0
    (∃ p : AxisPath s x,
      p.length = axisLength a b s x hm hp ∧
      (∀ z, p.Visits z → a ≤ z ∧ z ≤ b) ∧ p.Visits a ∧ p.Visits b ∧
      (∀ t ∈ walls, p.Licenses t)) ∧
    (∀ p : AxisPath s x,
      (∀ z, p.Visits z → a ≤ z ∧ z ≤ b) → p.Visits a → p.Visits b →
      (∀ t ∈ walls, p.Licenses t) → axisLength a b s x hm hp ≤ p.length) := by
  classical
  dsimp only
  have hm1 : (if a ∈ walls then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hp1 : (if b+1 ∈ walls then 1 else 0) ≤ 1 := by split_ifs <;> omega
  constructor
  · obtain ⟨p, hl, hb, ha, hB, hmreq, hpreq⟩ :=
      extremal_attained s x a b _ _ hs hx hm1 hp1
    refine ⟨p, hl, hb, ha, hB, ?_⟩
    intro t ht
    have htB := hw t ht
    by_cases hta : t = a
    · subst t; exact hmreq (by simp [ht])
    by_cases htb : t = b+1
    · subst t; exact hpreq (by simp [ht])
    exact p.internal_license ha hB (by omega) (by omega)
  · intro p hb ha hB hlicenses
    apply p.extremal_lower hb ha hB hm1 hp1
    · intro hm
      have hamem : a ∈ walls := by by_contra h; simp [h] at hm
      exact hlicenses a hamem
    · intro hp
      have hbmem : b+1 ∈ walls := by by_contra h; simp [h] at hp
      exact hlicenses (b+1) hbmem

end AxisPath

/-- Extend the existing finite coordinate word by one licensed step. -/
def CoordinateWord.snoc {n : ℕ} (W : CoordinateWord n) (y t : ℕ)
    (hl : LicensedWall (W.cells (Fin.last n)) y t) : CoordinateWord (n+1) where
  cells := Fin.lastCases y W.cells
  walls := Fin.lastCases t W.walls
  licensed := by
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa using hl
    · change LicensedWall (Fin.lastCases y W.cells j.castSucc.castSucc)
        (Fin.lastCases y W.cells j.castSucc.succ) (Fin.lastCases t W.walls j.castSucc)
      rw [Fin.succ_castSucc]
      simpa only [Fin.lastCases_castSucc] using W.licensed j

namespace AxisPath

/-- Re-encoding a concrete path in the supplied Fin-indexed word type. -/
theorem exists_coordinateWord {s x : ℕ} (p : AxisPath s x) :
    ∃ W : CoordinateWord p.length,
      W.cells 0 = s ∧ W.cells (Fin.last p.length) = x ∧
      (∀ z, (∃ k, W.cells k = z) ↔ p.Visits z) ∧
      (∀ t, (∃ k, W.walls k = t) ↔ p.Licenses t) := by
  induction p with
  | nil =>
    let W : CoordinateWord 0 := ⟨fun _ => s, Fin.elim0, fun k => Fin.elim0 k⟩
    refine ⟨W, rfl, rfl, ?_, ?_⟩
    · intro z; simp only [W, Visits]; constructor
      · rintro ⟨k, hk⟩; exact hk.symm
      · intro hz; exact ⟨0, hz.symm⟩
    · intro t; simp [W, Licenses, length]
  | @snoc x p y t hl ih =>
    obtain ⟨W, hs, hx, hv, hw⟩ := ih
    simp only [length]
    let V := W.snoc y t (by simpa only [hx] using hl)
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · have hzero : (0 : Fin (p.length+1+1)) = (0 : Fin (p.length+1)).castSucc := rfl
      change Fin.lastCases y W.cells 0 = s
      rw [hzero, Fin.lastCases_castSucc]; exact hs
    · simp [V, CoordinateWord.snoc]
    · intro z
      simp only [Visits]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.lastCases ?_ (fun j => ?_) k
        · intro hk; exact Or.inr (by simpa [V, CoordinateWord.snoc] using hk.symm)
        · intro hk; exact Or.inl ((hv z).mp ⟨j, by simpa [V, CoordinateWord.snoc] using hk⟩)
      · rintro (hz | hz)
        · obtain ⟨k, hk⟩ := (hv z).mpr hz
          exact ⟨k.castSucc, by simpa [V, CoordinateWord.snoc] using hk⟩
        · exact ⟨Fin.last _, by simpa [V, CoordinateWord.snoc] using hz.symm⟩
    · intro u
      simp only [Licenses]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.lastCases ?_ (fun j => ?_) k
        · intro hk; exact Or.inr (by simpa [V, CoordinateWord.snoc] using hk.symm)
        · intro hk; exact Or.inl ((hw u).mp ⟨j, by simpa [V, CoordinateWord.snoc] using hk⟩)
      · rintro (hu | hu)
        · obtain ⟨k, hk⟩ := (hw u).mpr hu
          exact ⟨k.castSucc, by simpa [V, CoordinateWord.snoc] using hk⟩
        · exact ⟨Fin.last _, by simpa [V, CoordinateWord.snoc] using hu.symm⟩

end AxisPath

/-- Split an existential index into the last point and its prefix. -/
theorem exists_fin_last {n : ℕ} (P : Fin (n+1) → Prop) :
    (∃ k, P k) ↔ (∃ k : Fin n, P k.castSucc) ∨ P (Fin.last n) := by
  constructor
  · rintro ⟨k, hk⟩
    revert hk
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact Or.inr
    · intro hj; exact Or.inl ⟨j, hj⟩
  · rintro (⟨k, hk⟩ | hk)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last _, hk⟩

/-- Every supplied finite coordinate word is a concrete axis path with
exactly the same positions, licenses and number of steps. -/
theorem CoordinateWord.exists_axisPath {n : ℕ} (W : CoordinateWord n) :
    ∃ p : AxisPath (W.cells 0) (W.cells (Fin.last n)),
      p.length = n ∧
      (∀ z, p.Visits z ↔ ∃ k, W.cells k = z) ∧
      (∀ t, p.Licenses t ↔ ∃ k, W.walls k = t) := by
  induction n with
  | zero =>
    refine ⟨.nil (W.cells 0), rfl, ?_, ?_⟩
    · intro z; rw [AxisPath.Visits.eq_1]
      constructor
      · intro hz; exact ⟨0, hz.symm⟩
      · rintro ⟨k, hk⟩
        have : k = 0 := by apply Fin.ext; have := k.isLt; simp only [Fin.val_zero]; omega
        subst k; exact hk.symm
    · intro t; simp [AxisPath.Licenses]
  | succ n ih =>
    let V : CoordinateWord n :=
      ⟨fun k => W.cells k.castSucc, fun k => W.walls k.castSucc, by
        intro k
        simpa only [Fin.castSucc_succ] using W.licensed k.castSucc⟩
    obtain ⟨p, hp, hv, hw⟩ := ih V
    have hl : LicensedWall (V.cells (Fin.last n)) (W.cells (Fin.last (n+1)))
        (W.walls (Fin.last n)) := by
      simpa only [V, Fin.succ_last] using W.licensed (Fin.last n)
    let q := AxisPath.snoc p (W.cells (Fin.last (n+1))) (W.walls (Fin.last n)) hl
    refine ⟨q, ?_, ?_, ?_⟩
    · change p.length + 1 = n + 1
      exact congrArg (fun k : ℕ => k + 1) hp
    · intro z
      dsimp only [q]
      rw [AxisPath.Visits.eq_2]
      rw [exists_fin_last (fun k => W.cells k = z)]
      constructor <;> rintro (h | h)
      · exact Or.inl ((hv z).mp h)
      · exact Or.inr h.symm
      · exact Or.inl ((hv z).mpr h)
      · exact Or.inr h.symm
    · intro t
      dsimp only [q]
      rw [AxisPath.Licenses.eq_2]
      rw [exists_fin_last (fun k => W.walls k = t)]
      constructor <;> rintro (h | h)
      · exact Or.inl ((hw t).mp h)
      · exact Or.inr h.symm
      · exact Or.inl ((hw t).mpr h)
      · exact Or.inr h.symm

/-- The exact minimum in the original coordinate-word representation.
The length is attained, and every word with these actual extrema and assigned
licenses has at least that length. No optimizer or formula is assumed. -/
theorem coordinateWord_exact_minimum (s x a b : ℕ) (walls : Finset ℕ)
    (hs : a ≤ s ∧ s ≤ b) (hx : a ≤ x ∧ x ≤ b)
    (hw : ∀ t ∈ walls, a ≤ t ∧ t ≤ b+1) :
    let ell := axisLength a b s x (if a ∈ walls then 1 else 0)
      (if b+1 ∈ walls then 1 else 0)
    (∃ W : CoordinateWord ell,
      W.cells 0 = s ∧ W.cells (Fin.last ell) = x ∧
      (∀ k, a ≤ W.cells k ∧ W.cells k ≤ b) ∧
      (∃ k, W.cells k = a) ∧ (∃ k, W.cells k = b) ∧
      (∀ t ∈ walls, ∃ k, W.walls k = t)) ∧
    (∀ (n : ℕ) (W : CoordinateWord n),
      W.cells 0 = s → W.cells (Fin.last n) = x →
      (∀ k, a ≤ W.cells k ∧ W.cells k ≤ b) →
      (∃ k, W.cells k = a) → (∃ k, W.cells k = b) →
      (∀ t ∈ walls, ∃ k, W.walls k = t) → ell ≤ n) := by
  classical
  dsimp only
  obtain ⟨hatt, hlower⟩ := AxisPath.exact_minimum s x a b walls hs hx hw
  constructor
  · obtain ⟨p, hp, hb, ha, hB, hlicenses⟩ := hatt
    obtain ⟨W, hstart, hfinish, hv, hw⟩ := p.exists_coordinateWord
    have hh : ∃ W : CoordinateWord p.length,
        W.cells 0 = s ∧ W.cells (Fin.last p.length) = x ∧
        (∀ k, a ≤ W.cells k ∧ W.cells k ≤ b) ∧
        (∃ k, W.cells k = a) ∧ (∃ k, W.cells k = b) ∧
        (∀ t ∈ walls, ∃ k, W.walls k = t) := by
      refine ⟨W, hstart, hfinish, ?_, (hv a).mpr ha, (hv b).mpr hB, ?_⟩
      · intro k; exact hb _ ((hv _).mp ⟨k, rfl⟩)
      · intro t ht; exact (hw t).mpr (hlicenses t ht)
    rwa [hp] at hh
  · intro n W hstart hfinish hb ha hB hlicenses
    obtain ⟨p, hp, hv, hw⟩ := W.exists_axisPath
    have hpB : ∀ z, p.Visits z → a ≤ z ∧ z ≤ b := by
      intro z hz; obtain ⟨k, rfl⟩ := (hv z).mp hz; exact hb k
    have hh := p.extremal_lower hpB ((hv a).mpr ha) ((hv b).mpr hB)
      (hm := if a ∈ walls then 1 else 0) (hp := if b+1 ∈ walls then 1 else 0)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by intro h; apply (hw a).mpr; apply hlicenses; by_contra hn; simp [hn] at h)
      (by intro h; apply (hw (b+1)).mpr; apply hlicenses; by_contra hn; simp [hn] at h)
    simpa only [hstart, hfinish, hp] using hh

/-- The supplied collapsed two-hold word and lower bound remain the exact
collapsed optimizer, consistent with the general axis minimum theorem. -/
theorem collapsed_two_exterior_exact (a : ℕ) :
    (∃ W : CoordinateWord 2,
      (∀ k, W.cells k = a) ∧ (∃ k, W.walls k = a) ∧ (∃ k, W.walls k = a+1)) ∧
    (∀ (n : ℕ) (W : CoordinateWord n),
      (∃ k, W.walls k = a) → (∃ k, W.walls k = a+1) → 2 ≤ n) := by
  exact ⟨⟨collapsedTwoHolds a, collapsedTwoHolds_spec a⟩,
    fun _ W hm hp => W.two_exterior_walls_lower a hm hp⟩

end FractionalDimension.CarrierGeometry
