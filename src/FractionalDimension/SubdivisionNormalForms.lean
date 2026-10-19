import FractionalDimension.SubdivisionGrid

/-!
# Normal forms and face localization in the physical subdivision quotient

These proofs concern the actual quotient by canonical original incidence keys.
They do not replace physical vertices by a disjoint union of face grids.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- Interior coordinates are strictly away from all four original sides. -/
def StrictInterior {L : ℕ} (p : Grid L) : Prop :=
  0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < L ∧ 0 < (p.2 : ℕ) ∧ (p.2 : ℕ) < L

/-- The quotient identifies exactly equal canonical keys. -/
theorem siteKey_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (siteKey C L) := by
  intro v w h
  induction v using Quotient.inductionOn with
  | h a =>
    induction w using Quotient.inductionOn with
    | h b => exact (site_eq_iff_key_eq C L a b).mpr h

@[simp] theorem siteKey_site (C : TannerSquares X Q Z F) (L : ℕ)
    (v : RawVertex C L) : siteKey C L (site C L v) = rawKey C L v := rfl

/-- A canonical interior key has a unique raw representative, in its own face. -/
theorem rawKey_eq_interior_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (r : RawVertex C L) (f : F) (u v : ℕ) :
    rawKey C L r = VertexKey.interior f u v ↔
      ∃ p : Grid L, r = .face f p ∧ (p.1 : ℕ) = u ∧ (p.2 : ℕ) = v ∧
        StrictInterior p := by
  cases r with
  | oldX x => simp [rawKey]
  | oldQ q => simp [rawKey]
  | oldZ z => simp [rawKey]
  | xEdge e t =>
    simp only [rawKey]
    split_ifs <;> simp
  | zEdge e t =>
    simp only [rawKey]
    split_ifs <;> simp
  | face g p =>
    constructor
    · intro h
      dsimp only [rawKey, faceKey] at h
      split_ifs at h with h00 hL0 hLL h0L hv0 huL hvL hu0
      simp only [VertexKey.interior.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨p, rfl, rfl, rfl, ?_⟩
      have hp0 := p.1.isLt
      have hp1 := p.2.isLt
      unfold StrictInterior
      omega
    · rintro ⟨q, h, hu, hv, hq⟩
      cases h
      rcases hq with ⟨hu0, huL, hv0, hvL⟩
      simpa only [rawKey, hu, hv] using
        strict_interior_key C L f _ _ (hu ▸ hu0) (hv ▸ hv0) (hu ▸ huL) (hv ▸ hvL)

/-- Every edge touching a strict face interior is represented in that same face. -/
theorem interior_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (p : Grid L) (hp : StrictInterior p) (w : Site C L) :
    UnitAdj C L (site C L (.face f p)) w ↔
      ∃ q : Grid L, site C L (.face f q) = w ∧ gridAdj p q := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hkey : rawKey C L a = VertexKey.interior f p.1 p.2 := by
      have he := congrArg (siteKey C L) ha
      rw [siteKey_site, siteKey_site] at he
      exact he.trans (strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2)
    obtain ⟨r, rfl, hr0, hr1, _⟩ := (rawKey_eq_interior_iff C L a f _ _).mp hkey
    have hr : r = p := Prod.ext (Fin.ext hr0) (Fin.ext hr1)
    subst r
    cases b with
    | oldX x => cases hab
    | oldQ q => cases hab
    | oldZ z => cases hab
    | xEdge e t => cases hab
    | zEdge e t => cases hab
    | face g q =>
      rcases hab with ⟨rfl, hpq⟩
      exact ⟨q, hb, hpq⟩
  · rintro ⟨q, hq, hpq⟩
    exact ⟨.face f p, .face f q, rfl, hq, rfl, hpq⟩

/-- Unit adjacency is symmetric, including edges shared by many glued faces. -/
theorem unitAdj_symm (C : TannerSquares X Q Z F) (L : ℕ)
    {v w : Site C L} (h : UnitAdj C L v w) : UnitAdj C L w v := by
  rcases h with ⟨a, b, ha, hb, hab⟩
  refine ⟨b, a, hb, ha, ?_⟩
  cases a <;> cases b <;> simp_all [rawUnitAdj, gridAdj, near, eq_comm, or_comm]

/-- The six canonical kinds of physical vertices, without duplicated boundary copies. -/
inductive SiteNormalForm (C : TannerSquares X Q Z F) (L : ℕ) : Site C L → Prop
  | oldX (x : X) : SiteNormalForm C L (site C L (.oldX x))
  | oldQ (q : Q) : SiteNormalForm C L (site C L (.oldQ q))
  | oldZ (z : Z) : SiteNormalForm C L (site C L (.oldZ z))
  | xEdge (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
      SiteNormalForm C L (site C L (.xEdge e t))
  | zEdge (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
      SiteNormalForm C L (site C L (.zEdge e t))
  | interior (f : F) (p : Grid L) (hp : StrictInterior p) :
      SiteNormalForm C L (site C L (.face f p))

theorem xEdge_normalForm (C : TannerSquares X Q Z F) (L : ℕ)
    (e : XEdge C) (t : Fin (L + 1)) : SiteNormalForm C L (site C L (.xEdge e t)) := by
  by_cases ht0 : (t : ℕ) = 0
  · have hs : site C L (.xEdge e t) = site C L (.oldX e.val.1) := by
      apply (site_eq_iff_key_eq C L _ _).mpr
      simp [rawKey, ht0]
    rw [hs]
    exact .oldX _
  · by_cases htL : (t : ℕ) = L
    · have hs : site C L (.xEdge e t) = site C L (.oldQ e.val.2) := by
        apply (site_eq_iff_key_eq C L _ _).mpr
        have hLne : L ≠ 0 := by omega
        simp [rawKey, htL, hLne]
      rw [hs]
      exact .oldQ _
    · exact .xEdge e t (Nat.pos_of_ne_zero ht0) (by have := t.isLt; omega)

theorem zEdge_normalForm (C : TannerSquares X Q Z F) (L : ℕ)
    (e : ZEdge C) (t : Fin (L + 1)) : SiteNormalForm C L (site C L (.zEdge e t)) := by
  by_cases ht0 : (t : ℕ) = 0
  · have hs : site C L (.zEdge e t) = site C L (.oldZ e.val.1) := by
      apply (site_eq_iff_key_eq C L _ _).mpr
      simp [rawKey, ht0]
    rw [hs]
    exact .oldZ _
  · by_cases htL : (t : ℕ) = L
    · have hs : site C L (.zEdge e t) = site C L (.oldQ e.val.2) := by
        apply (site_eq_iff_key_eq C L _ _).mpr
        have hLne : L ≠ 0 := by omega
        simp [rawKey, htL, hLne]
      rw [hs]
      exact .oldQ _
    · exact .zEdge e t (Nat.pos_of_ne_zero ht0) (by have := t.isLt; omega)

/-- Boundary face vertices reduce to their original incidence-edge representatives. -/
theorem face_normalForm (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (p : Grid L) : SiteNormalForm C L (site C L (.face f p)) := by
  by_cases hv0 : (p.2 : ℕ) = 0
  · have hp : p = (p.1, 0) := Prod.ext rfl (Fin.ext hv0)
    rw [hp, bottom_gluing C L hL]
    exact xEdge_normalForm C L _ _
  · by_cases huL : (p.1 : ℕ) = L
    · have hp : p = (Fin.last L, p.2) := Prod.ext (Fin.ext huL) rfl
      rw [hp, right_gluing C L hL]
      exact zEdge_normalForm C L _ _
    · by_cases hvL : (p.2 : ℕ) = L
      · have hp : p = (p.1, Fin.last L) := Prod.ext rfl (Fin.ext hvL)
        rw [hp, top_gluing C L hL]
        exact zEdge_normalForm C L _ _
      · by_cases hu0 : (p.1 : ℕ) = 0
        · have hp : p = (0, p.2) := Prod.ext (Fin.ext hu0) rfl
          rw [hp, left_gluing C L hL]
          exact xEdge_normalForm C L _ _
        · apply SiteNormalForm.interior
          have hp0 := p.1.isLt
          have hp1 := p.2.isLt
          unfold StrictInterior
          omega

/-- Every actual physical quotient vertex admits a canonical normal form. -/
theorem site_normalForm (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (v : Site C L) : SiteNormalForm C L v := by
  induction v using Quotient.inductionOn with
  | h r =>
    cases r with
    | oldX x => exact .oldX x
    | oldQ q => exact .oldQ q
    | oldZ z => exact .oldZ z
    | xEdge e t => exact xEdge_normalForm C L e t
    | zEdge e t => exact zEdge_normalForm C L e t
    | face f p => exact face_normalForm C L hL f p

/-- X-checks are old X checks, even interior X-edge points, or even-even interiors. -/
theorem xSite_normal_form (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (v : XSite C L) :
    (∃ x : X, v.val = site C L (.oldX x)) ∨
    (∃ (e : XEdge C) (t : Fin (L + 1)),
      0 < (t : ℕ) ∧ (t : ℕ) < L ∧ (t : ℕ) % 2 = 0 ∧
        v.val = site C L (.xEdge e t)) ∨
    (∃ (f : F) (p : Grid L), StrictInterior p ∧
      (p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) % 2 = 0 ∧ v.val = site C L (.face f p)) := by
  rcases v with ⟨v, hv⟩
  have hL : 0 < L := by omega
  cases site_normalForm C L hL v with
  | oldX x => exact Or.inl ⟨x, rfl⟩
  | oldQ q => simp [level_site, rawKey, keyLevel] at hv
  | oldZ z => simp [level_site, rawKey, keyLevel] at hv
  | xEdge e t ht0 htL =>
    right; left
    refine ⟨e, t, ht0, htL, ?_, rfl⟩
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    by_contra hp
    simp [hp] at hv
  | zEdge e t ht0 htL =>
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    split_ifs at hv
  | interior f p hp =>
    right; right
    have hg : gridLevel p.1 p.2 = 0 := (level_face_site C L hodd f p).symm.trans hv
    obtain ⟨hp0, hp1⟩ := (gridLevel_zero_iff _ _).mp hg
    exact ⟨f, p, hp, hp0, hp1, rfl⟩

/-- Z-checks are old Z checks, even interior Z-edge points, or odd-odd interiors. -/
theorem zSite_normal_form (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (v : ZSite C L) :
    (∃ z : Z, v.val = site C L (.oldZ z)) ∨
    (∃ (e : ZEdge C) (t : Fin (L + 1)),
      0 < (t : ℕ) ∧ (t : ℕ) < L ∧ (t : ℕ) % 2 = 0 ∧
        v.val = site C L (.zEdge e t)) ∨
    (∃ (f : F) (p : Grid L), StrictInterior p ∧
      (p.1 : ℕ) % 2 = 1 ∧ (p.2 : ℕ) % 2 = 1 ∧ v.val = site C L (.face f p)) := by
  rcases v with ⟨v, hv⟩
  have hL : 0 < L := by omega
  cases site_normalForm C L hL v with
  | oldX x => simp [level_site, rawKey, keyLevel] at hv
  | oldQ q => simp [level_site, rawKey, keyLevel] at hv
  | oldZ z => exact Or.inl ⟨z, rfl⟩
  | xEdge e t ht0 htL =>
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    split_ifs at hv
    contradiction
  | zEdge e t ht0 htL =>
    right; left
    refine ⟨e, t, ht0, htL, ?_, rfl⟩
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    by_contra hp
    simp [hp] at hv
  | interior f p hp =>
    right; right
    have hg : gridLevel p.1 p.2 = 2 := (level_face_site C L hodd f p).symm.trans hv
    obtain ⟨hp0, hp1⟩ := (gridLevel_two_iff _ _).mp hg
    exact ⟨f, p, hp, hp0, hp1, rfl⟩

/-- Coordinates on a fixed named face can be read back from the glued keys.
The two qubit corners being distinct is essential here. -/
noncomputable def faceCoordinates (C : TannerSquares X Q Z F) (L : ℕ) (f : F) :
    VertexKey X Q Z F → ℕ × ℕ := by
  classical
  exact fun k => match k with
    | .oldX _ => (0, 0)
    | .oldQ q => if q = C.q0 f then (L, 0) else (0, L)
    | .oldZ _ => (L, L)
    | .xEdge _ q t => if q = C.q0 f then (t, 0) else (0, t)
    | .zEdge _ q t => if q = C.q0 f then (L, L - t) else (L - t, L)
    | .interior _ u v => (u, v)

/-- Even boundary identifications never collapse two vertices of one face. -/
theorem faceCoordinates_faceKey (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    faceCoordinates C L f (faceKey C L f u v) = (u, v) := by
  classical
  have hq : C.q1 f ≠ C.q0 f := (C.q_ne f).symm
  unfold faceKey
  split_ifs with h00 hL0 hLL h0L hv0 huL hvL hu0
  · rcases h00 with ⟨rfl, rfl⟩
    rfl
  · rcases hL0 with ⟨rfl, rfl⟩
    simp [faceCoordinates]
  · rcases hLL with ⟨rfl, rfl⟩
    rfl
  · rcases h0L with ⟨rfl, rfl⟩
    simp [faceCoordinates, hq]
  · subst v
    simp [faceCoordinates]
  · subst u
    simp only [faceCoordinates, ↓reduceIte]
    congr 1
    omega
  · subst v
    simp only [faceCoordinates, hq, ↓reduceIte]
    congr 1
    omega
  · subst u
    simp [faceCoordinates, hq]
  · rfl

/-- The entire finite grid of each named face embeds into the physical quotient. -/
theorem face_site_injective (C : TannerSquares X Q Z F) (L : ℕ) (f : F) :
    Function.Injective (fun p : Grid L => site C L (.face f p)) := by
  intro p q h
  have hk := (site_eq_iff_key_eq C L (.face f p) (.face f q)).mp h
  change faceKey C L f p.1 p.2 = faceKey C L f q.1 q.2 at hk
  have hc := congrArg (faceCoordinates C L f) hk
  rw [faceCoordinates_faceKey C L f _ _ (by omega) (by omega),
    faceCoordinates_faceKey C L f _ _ (by omega) (by omega)] at hc
  exact Prod.ext (Fin.ext (congrArg Prod.fst hc)) (Fin.ext (congrArg Prod.snd hc))

/-- A grid neighbor of an even-even strict interior has two positive coordinates. -/
theorem interior_X_neighbor_positive {L : ℕ} (p q : Grid L)
    (hp : StrictInterior p) (hx : gridLevel p.1 p.2 = 0) (hpq : gridAdj p q) :
    0 < (q.1 : ℕ) ∧ 0 < (q.2 : ℕ) := by
  obtain ⟨hu, hv⟩ := (gridLevel_zero_iff _ _).mp hx
  rcases hp with ⟨hp0, hpL0, hp1, hpL1⟩
  simp only [gridAdj, near, Fin.ext_iff] at hpq
  omega

/-- A grid neighbor of an odd-odd strict interior stays below the odd far sides. -/
theorem interior_Z_neighbor_lt {L : ℕ} (hodd : L % 2 = 1) (p q : Grid L)
    (hp : StrictInterior p) (hz : gridLevel p.1 p.2 = 2) (hpq : gridAdj p q) :
    (q.1 : ℕ) < L ∧ (q.2 : ℕ) < L := by
  obtain ⟨hu, hv⟩ := (gridLevel_two_iff _ _).mp hz
  rcases hp with ⟨hp0, hpL0, hp1, hpL1⟩
  simp only [gridAdj, near, Fin.ext_iff] at hpq
  omega

/-- Different named faces cannot share a data neighbor of strict X and Z interiors.
X-side neighbors can reach only Z boundaries; Z-side neighbors only X boundaries. -/
theorem interior_XZ_common_same_face (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f g : F) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r)
    (hx : gridLevel p.1 p.2 = 0) (hz : gridLevel r.1 r.2 = 2)
    (w : Site C L)
    (hxw : UnitAdj C L (site C L (.face f p)) w)
    (hzw : UnitAdj C L (site C L (.face g r)) w) : f = g := by
  obtain ⟨q, hq, hpq⟩ := (interior_unitAdj_iff C L f p hp w).mp hxw
  obtain ⟨s, hs, hrs⟩ := (interior_unitAdj_iff C L g r hr w).mp hzw
  have hk := (site_eq_iff_key_eq C L (.face f q) (.face g s)).mp (hq.trans hs.symm)
  change faceKey C L f q.1 q.2 = faceKey C L g s.1 s.2 at hk
  obtain ⟨hq0, hq1⟩ := interior_X_neighbor_positive p q hp hx hpq
  obtain ⟨hs0, hs1⟩ := interior_Z_neighbor_lt hodd r s hr hz hrs
  simp only [faceKey, ne_of_gt hq0, ne_of_gt hq1, ne_of_lt hs0, ne_of_lt hs1,
    false_and, and_false, ↓reduceIte] at hk
  split_ifs at hk
  exact (VertexKey.interior.inj hk).1

/-- Common physical neighbors of two interiors in one face are precisely the
images of the common grid neighbors; boundary copies introduce no multiplicity. -/
theorem interior_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (p r : Grid L) (hp : StrictInterior p) (hr : StrictInterior r)
    (w : Site C L) :
    (UnitAdj C L (site C L (.face f p)) w ∧
      UnitAdj C L (site C L (.face f r)) w) ↔
    ∃ q : Grid L, site C L (.face f q) = w ∧ gridAdj p q ∧ gridAdj r q := by
  constructor
  · rintro ⟨hxw, hzw⟩
    obtain ⟨q, hq, hpq⟩ := (interior_unitAdj_iff C L f p hp w).mp hxw
    obtain ⟨s, hs, hrs⟩ := (interior_unitAdj_iff C L f r hr w).mp hzw
    have heq : q = s := face_site_injective C L f (hq.trans hs.symm)
    subst s
    exact ⟨q, hq, hpq, hrs⟩
  · rintro ⟨q, hq, hpq, hrq⟩
    exact ⟨(interior_unitAdj_iff C L f p hp w).mpr ⟨q, hq, hpq⟩,
      (interior_unitAdj_iff C L f r hr w).mpr ⟨q, hq, hrq⟩⟩

/-- No physical common data point is created between distinct-face interiors. -/
theorem different_face_interiors_no_common (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f g : F) (hfg : f ≠ g) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r)
    (hx : gridLevel p.1 p.2 = 0) (hz : gridLevel r.1 r.2 = 2)
    (w : Site C L) :
    ¬ (UnitAdj C L (site C L (.face f p)) w ∧
      UnitAdj C L (site C L (.face g r)) w) := by
  rintro ⟨hxw, hzw⟩
  exact hfg (interior_XZ_common_same_face C L hodd f g p r hp hr hx hz w hxw hzw)

/-- Grid neighbors of an X check are actual data vertices. -/
theorem gridAdj_zero_level_one {L : ℕ} (p q : Grid L)
    (hx : gridLevel p.1 p.2 = 0) (hpq : gridAdj p q) : gridLevel q.1 q.2 = 1 := by
  obtain ⟨hu, hv⟩ := (gridLevel_zero_iff _ _).mp hx
  simp only [gridAdj, near, Fin.ext_iff] at hpq
  unfold gridLevel
  split_ifs <;> omega

open scoped Classical

section FiniteCommonData

variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Common data support in the genuine glued physical incidence matrices. -/
noncomputable def commonData (C : TannerSquares X Q Z F) (L : ℕ)
    (x z : Site C L) : Finset (QSite C L) := by
  classical
  exact Finset.univ.filter (fun w => UnitAdj C L x w.val ∧ UnitAdj C L z w.val)

@[simp] theorem mem_commonData (C : TannerSquares X Q Z F) (L : ℕ)
    (x z : Site C L) (w : QSite C L) :
    w ∈ commonData C L x z ↔ UnitAdj C L x w.val ∧ UnitAdj C L z w.val := by
  classical
  simp [commonData]

/-- Physical deduplication preserves the exact common-support count for two
strict interiors of one face, including any common point on its boundary. -/
theorem interior_commonData_card (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r) (hx : gridLevel p.1 p.2 = 0) :
    (commonData C L (site C L (.face f p)) (site C L (.face f r))).card =
      (gridCommon p r).card := by
  classical
  symm
  refine Finset.card_bij (fun q hq =>
    (⟨site C L (.face f q), (level_face_site C L hodd f q).trans
      (gridAdj_zero_level_one p q hx (Finset.mem_filter.mp hq).2.1)⟩ :
        QSite C L)) ?_ ?_ ?_
  · intro q hq
    have hqr : gridAdj p q ∧ gridAdj r q := (Finset.mem_filter.mp hq).2
    apply (mem_commonData C L _ _ _).mpr
    exact (interior_common_iff C L f p r hp hr _).mpr ⟨q, rfl, hqr.1, hqr.2⟩
  · intro q hq s hs heq
    apply face_site_injective C L f
    exact congrArg (fun w : QSite C L => w.val) heq
  · intro w hw
    obtain ⟨q, hq, hpq, hrq⟩ :=
      (interior_common_iff C L f p r hp hr w.val).mp ((mem_commonData C L _ _ w).mp hw)
    have hqm : q ∈ gridCommon p r := by simp [gridCommon, hpq, hrq]
    exact ⟨q, hqm, Subtype.ext hq⟩

/-- Two physical strict-interior X/Z checks have either zero or two common
qubits, without any assumption on how many faces meet an original edge. -/
theorem interior_XZ_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f g : F) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r)
    (hx : gridLevel p.1 p.2 = 0) (hz : gridLevel r.1 r.2 = 2) :
    (commonData C L (site C L (.face f p)) (site C L (.face g r))).card = 0 ∨
      (commonData C L (site C L (.face f p)) (site C L (.face g r))).card = 2 := by
  classical
  by_cases hfg : f = g
  · subst g
    rw [interior_commonData_card C L hodd f p r hp hr hx]
    obtain ⟨hp0, hp1⟩ := (gridLevel_zero_iff _ _).mp hx
    obtain ⟨hr0, hr1⟩ := (gridLevel_two_iff _ _).mp hz
    apply gridCommon_card_eq_zero_or_two
    · intro heq
      have hv := congrArg (fun t : Fin (L + 1) => t.val % 2) heq
      omega
    · intro heq
      have hv := congrArg (fun t : Fin (L + 1) => t.val % 2) heq
      omega
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact different_face_interiors_no_common C L hodd f g hfg p r hp hr hx hz w.val
      ((mem_commonData C L _ _ w).mp hw)

/-- The binary overlap is the parity of the deduplicated common data support. -/
theorem physical_overlap_eq_commonData_card (C : TannerSquares X Q Z F) (L : ℕ)
    (x z : Site C L) :
    (∑ w : QSite C L, (if UnitAdj C L x w.val then (1 : F2) else 0) *
      (if UnitAdj C L z w.val then (1 : F2) else 0)) =
      ((commonData C L x z).card : F2) := by
  classical
  calc
    _ = ∑ w : QSite C L, if UnitAdj C L x w.val ∧ UnitAdj C L z w.val then (1 : F2) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hx : UnitAdj C L x w.val <;> by_cases hz : UnitAdj C L z w.val <;> simp [hx, hz]
    _ = ((commonData C L x z).card : F2) := by
      simpa only [commonData] using
        (Finset.sum_boole (fun w : QSite C L => UnitAdj C L x w.val ∧ UnitAdj C L z w.val)
          Finset.univ :
          (∑ w : QSite C L, if UnitAdj C L x w.val ∧ UnitAdj C L z w.val then (1 : F2) else 0) = _)

/-- The full interior-by-interior block of the actual physical X/Z row product
vanishes for every odd subdivision size, not merely for isolated face grids. -/
theorem interior_XZ_overlap_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f g : F) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r)
    (hx : gridLevel p.1 p.2 = 0) (hz : gridLevel r.1 r.2 = 2) :
    (∑ w : QSite C L, (if UnitAdj C L (site C L (.face f p)) w.val then (1 : F2) else 0) *
      (if UnitAdj C L (site C L (.face g r)) w.val then (1 : F2) else 0)) = 0 := by
  classical
  rw [physical_overlap_eq_commonData_card]
  rcases interior_XZ_commonData_card_zero_or_two C L hodd f g p r hp hr hx hz with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

/-- Direct matrix form: every pair of actual physical X/Z rows represented by
strict interiors has zero binary inner product after all boundary gluing. -/
theorem interior_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L) (f g : F) (p r : Grid L)
    (hp : StrictInterior p) (hr : StrictInterior r)
    (hxp : x.val = site C L (.face f p)) (hzr : z.val = site C L (.face g r)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  have hx : gridLevel p.1 p.2 = 0 := by
    rw [← level_face_site C L hodd f p, ← hxp]
    exact x.property
  have hz : gridLevel r.1 r.2 = 2 := by
    rw [← level_face_site C L hodd g r, ← hzr]
    exact z.property
  simpa only [HXsub, HZsub, hxp, hzr] using
    interior_XZ_overlap_zero C L hodd f g p r hp hr hx hz

end FiniteCommonData

end FractionalDimension.Subdivision