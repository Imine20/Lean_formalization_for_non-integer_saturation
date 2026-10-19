import FractionalDimension.CSSMatrices
import Mathlib.Tactic

/-!
# Physical odd-square subdivision with canonical gluing and deduplicated edges

Vertices are quotiented by old vertex IDs, original incidence-edge IDs with
check-endpoint oriented parameters, and independent face-interior IDs.
Unit-edge adjacency is existential, so a shared edge is present once,
regardless of its incident-face multiplicity. No commutation theorem is a field.
-/

namespace FractionalDimension.Subdivision

/-- A named abstract Tanner square has four distinct typed corners; the two
qubit corners are distinct and each of its four original edges is present. -/
structure TannerSquares (X Q Z F : Type*) where
  HX : X → Q → F2
  HZ : Z → Q → F2
  x : F → X
  z : F → Z
  q0 : F → Q
  q1 : F → Q
  q_ne : ∀ f, q0 f ≠ q1 f
  xq0 : ∀ f, HX (x f) (q0 f) = 1
  xq1 : ∀ f, HX (x f) (q1 f) = 1
  zq0 : ∀ f, HZ (z f) (q0 f) = 1
  zq1 : ∀ f, HZ (z f) (q1 f) = 1

variable {X Q Z F : Type*}

/-- Keys retain actual original incidence IDs and never identify distinct interiors. -/
inductive VertexKey (X Q Z F : Type*) where
  | oldX : X → VertexKey X Q Z F
  | oldQ : Q → VertexKey X Q Z F
  | oldZ : Z → VertexKey X Q Z F
  | xEdge : X → Q → ℕ → VertexKey X Q Z F
  | zEdge : Z → Q → ℕ → VertexKey X Q Z F
  | interior : F → ℕ → ℕ → VertexKey X Q Z F
  deriving DecidableEq

abbrev Grid (L : ℕ) := Fin (L + 1) × Fin (L + 1)

def gridLevel (u v : ℕ) : ℕ :=
  if u % 2 = 0 then (if v % 2 = 0 then 0 else 1)
  else (if v % 2 = 0 then 1 else 2)

def keyLevel : VertexKey X Q Z F → ℕ
  | .oldX _ => 0
  | .oldQ _ => 1
  | .oldZ _ => 2
  | .xEdge _ _ t => if t % 2 = 0 then 0 else 1
  | .zEdge _ _ t => if t % 2 = 0 then 2 else 1
  | .interior _ u v => gridLevel u v

def faceKey (C : TannerSquares X Q Z F) (L : ℕ) (f : F) (u v : ℕ) :
    VertexKey X Q Z F :=
  if u = 0 ∧ v = 0 then .oldX (C.x f)
  else if u = L ∧ v = 0 then .oldQ (C.q0 f)
  else if u = L ∧ v = L then .oldZ (C.z f)
  else if u = 0 ∧ v = L then .oldQ (C.q1 f)
  else if v = 0 then .xEdge (C.x f) (C.q0 f) u
  else if u = L then .zEdge (C.z f) (C.q0 f) (L - v)
  else if v = L then .zEdge (C.z f) (C.q1 f) (L - u)
  else if u = 0 then .xEdge (C.x f) (C.q1 f) v
  else .interior f u v

abbrev XEdge (C : TannerSquares X Q Z F) := {e : X × Q // C.HX e.1 e.2 = 1}
abbrev ZEdge (C : TannerSquares X Q Z F) := {e : Z × Q // C.HZ e.1 e.2 = 1}

/-- Include all original vertices and edges as well as all face grids, so
an incidence need not be invented or discarded according to face multiplicity. -/
inductive RawVertex (C : TannerSquares X Q Z F) (L : ℕ) where
  | oldX : X → RawVertex C L
  | oldQ : Q → RawVertex C L
  | oldZ : Z → RawVertex C L
  | xEdge : XEdge C → Fin (L + 1) → RawVertex C L
  | zEdge : ZEdge C → Fin (L + 1) → RawVertex C L
  | face : F → Grid L → RawVertex C L
  deriving Fintype

def rawKey (C : TannerSquares X Q Z F) (L : ℕ) :
    RawVertex C L → VertexKey X Q Z F
  | .oldX x => .oldX x
  | .oldQ q => .oldQ q
  | .oldZ z => .oldZ z
  | .xEdge e t =>
      if (t : ℕ) = 0 then .oldX e.val.1
      else if (t : ℕ) = L then .oldQ e.val.2
      else .xEdge e.val.1 e.val.2 t
  | .zEdge e t =>
      if (t : ℕ) = 0 then .oldZ e.val.1
      else if (t : ℕ) = L then .oldQ e.val.2
      else .zEdge e.val.1 e.val.2 t
  | .face f uv => faceKey C L f uv.1 uv.2

def gluingSetoid (C : TannerSquares X Q Z F) (L : ℕ) : Setoid (RawVertex C L) :=
  Setoid.ker (rawKey C L)

abbrev Site (C : TannerSquares X Q Z F) (L : ℕ) := Quotient (gluingSetoid C L)

def site (C : TannerSquares X Q Z F) (L : ℕ) (v : RawVertex C L) : Site C L :=
  Quotient.mk _ v

def siteKey (C : TannerSquares X Q Z F) (L : ℕ) : Site C L → VertexKey X Q Z F :=
  Quotient.lift (rawKey C L) (fun _ _ h => h)

def level (C : TannerSquares X Q Z F) (L : ℕ) (v : Site C L) : ℕ :=
  keyLevel (siteKey C L v)

@[simp] theorem site_eq_iff_key_eq (C : TannerSquares X Q Z F) (L : ℕ)
    (v w : RawVertex C L) : site C L v = site C L w ↔ rawKey C L v = rawKey C L w :=
  Quotient.eq

/-- The gluing is exactly the canonical equivalence, with no transitive
identification of different original edge IDs or face-interior labels. -/
@[simp] theorem level_site (C : TannerSquares X Q Z F) (L : ℕ) (v : RawVertex C L) :
    level C L (site C L v) = keyLevel (rawKey C L v) := rfl

def near (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

instance nearDecidable (a b : ℕ) : Decidable (near a b) := by
  unfold near
  infer_instance

def gridAdj {L : ℕ} (p q : Grid L) : Prop :=
  (near p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ near p.2 q.2)

instance gridAdjDecidable {L : ℕ} (p q : Grid L) : Decidable (gridAdj p q) := by
  unfold gridAdj
  infer_instance

def rawUnitAdj (C : TannerSquares X Q Z F) (L : ℕ) :
    RawVertex C L → RawVertex C L → Prop
  | .xEdge e t, .xEdge e' s => e = e' ∧ near t s
  | .zEdge e t, .zEdge e' s => e = e' ∧ near t s
  | .face f p, .face f' q => f = f' ∧ gridAdj p q
  | _, _ => False

/-- A physical edge is a proposition, not an incident-face sum modulo two. -/
def UnitAdj (C : TannerSquares X Q Z F) (L : ℕ) (v w : Site C L) : Prop :=
  ∃ a b : RawVertex C L, site C L a = v ∧ site C L b = w ∧ rawUnitAdj C L a b

abbrev XSite (C : TannerSquares X Q Z F) (L : ℕ) := {v : Site C L // level C L v = 0}
abbrev QSite (C : TannerSquares X Q Z F) (L : ℕ) := {v : Site C L // level C L v = 1}
abbrev ZSite (C : TannerSquares X Q Z F) (L : ℕ) := {v : Site C L // level C L v = 2}

/-- Exactly the manuscript's deduplicated physical X-check incidence matrix. -/
noncomputable def HXsub (C : TannerSquares X Q Z F) (L : ℕ) :
    Matrix (XSite C L) (QSite C L) F2 := by
  classical
  exact fun x q => if UnitAdj C L x.val q.val then 1 else 0

/-- Exactly the manuscript's deduplicated physical Z-check incidence matrix. -/
noncomputable def HZsub (C : TannerSquares X Q Z F) (L : ℕ) :
    Matrix (ZSite C L) (QSite C L) F2 := by
  classical
  exact fun z q => if UnitAdj C L z.val q.val then 1 else 0

@[simp] theorem HXsub_eq_one_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (x : XSite C L) (q : QSite C L) :
    HXsub C L x q = 1 ↔ UnitAdj C L x.val q.val := by
  classical
  simp [HXsub]

@[simp] theorem HZsub_eq_one_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (z : ZSite C L) (q : QSite C L) :
    HZsub C L z q = 1 ↔ UnitAdj C L z.val q.val := by
  classical
  simp [HZsub]

/-- Oddness makes both endpoint-oriented boundary colors agree with the grids. -/
theorem faceKey_level (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    keyLevel (faceKey C L f u v) = gridLevel u v := by
  unfold faceKey
  split_ifs with h00 hL0 hLL h0L hv0 huL hvL hu0
  · rcases h00 with ⟨rfl, rfl⟩
    simp [keyLevel, gridLevel]
  · rcases hL0 with ⟨rfl, rfl⟩
    simp [keyLevel, gridLevel, hodd]
  · rcases hLL with ⟨rfl, rfl⟩
    simp [keyLevel, gridLevel, hodd]
  · rcases h0L with ⟨rfl, rfl⟩
    simp [keyLevel, gridLevel, hodd]
  · subst v
    simp [keyLevel, gridLevel]
  · subst u
    have hparity : (L - v) % 2 = 0 ↔ v % 2 ≠ 0 := by omega
    simp only [keyLevel, gridLevel, hodd, one_ne_zero, ↓reduceIte]
    by_cases hvp : v % 2 = 0
    · have hnot : (L - v) % 2 ≠ 0 := by omega
      simp [hvp, hnot]
    · have hyes : (L - v) % 2 = 0 := hparity.mpr hvp
      simp [hvp, hyes]
  · subst v
    have hparity : (L - u) % 2 = 0 ↔ u % 2 ≠ 0 := by omega
    simp only [keyLevel, gridLevel, hodd, one_ne_zero, ↓reduceIte]
    by_cases hup : u % 2 = 0
    · have hnot : (L - u) % 2 ≠ 0 := by omega
      simp [hup, hnot]
    · have hyes : (L - u) % 2 = 0 := hparity.mpr hup
      simp [hup, hyes]
  · subst u
    simp [keyLevel, gridLevel]
  · rfl

theorem strict_interior_key (C : TannerSquares X Q Z F) (L : ℕ) (f : F)
    (u v : ℕ) (hu0 : 0 < u) (hv0 : 0 < v) (huL : u < L) (hvL : v < L) :
    faceKey C L f u v = VertexKey.interior f u v := by
  simp [faceKey, Nat.ne_of_gt hu0, Nat.ne_of_gt hv0, ne_of_lt huL, ne_of_lt hvL]


section FiniteVertices
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

noncomputable instance siteFintype (C : TannerSquares X Q Z F) (L : ℕ) :
    Fintype (Site C L) := by
  classical
  exact Fintype.ofSurjective (site C L)
    (fun v => Quotient.inductionOn v (fun a => ⟨a, rfl⟩))

end FiniteVertices

/-- Distinct face interiors remain distinct after the actual gluing quotient. -/
theorem strict_interiors_eq_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f g : F) (p q : Grid L)
    (hp0 : 0 < (p.1 : ℕ)) (hp1 : 0 < (p.2 : ℕ))
    (hpL0 : (p.1 : ℕ) < L) (hpL1 : (p.2 : ℕ) < L)
    (hq0 : 0 < (q.1 : ℕ)) (hq1 : 0 < (q.2 : ℕ))
    (hqL0 : (q.1 : ℕ) < L) (hqL1 : (q.2 : ℕ) < L) :
    site C L (.face f p) = site C L (.face g q) ↔ f = g ∧ p = q := by
  rw [site_eq_iff_key_eq]
  simp only [rawKey, strict_interior_key C L f _ _ hp0 hp1 hpL0 hpL1,
    strict_interior_key C L g _ _ hq0 hq1 hqL0 hqL1, VertexKey.interior.injEq]
  simp only [Prod.ext_iff, Fin.ext_iff]

/-- The face coloring descends to the physical quotient at every odd L. -/
theorem level_face_site (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (f : F) (p : Grid L) :
    level C L (site C L (.face f p)) = gridLevel p.1 p.2 :=
  faceKey_level C L hodd f p.1 p.2 (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)


/-- Bottom and left sides use original X-Q edge IDs with X-oriented parameters. -/
theorem bottom_gluing (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (t : Fin (L + 1)) :
    site C L (.face f (t, 0)) =
      site C L (.xEdge ⟨(C.x f, C.q0 f), C.xq0 f⟩ t) := by
  rw [site_eq_iff_key_eq]
  have h0L : (0 : ℕ) ≠ L := ne_of_lt hL
  have hL0 : L ≠ 0 := Nat.ne_zero_of_lt hL
  by_cases ht0 : (t : ℕ) = 0
  · simp_all [rawKey, faceKey]
  · by_cases htL : (t : ℕ) = L
    · simp_all [rawKey, faceKey]
    · simp_all [rawKey, faceKey]

theorem left_gluing (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (t : Fin (L + 1)) :
    site C L (.face f (0, t)) =
      site C L (.xEdge ⟨(C.x f, C.q1 f), C.xq1 f⟩ t) := by
  rw [site_eq_iff_key_eq]
  have h0L : (0 : ℕ) ≠ L := ne_of_lt hL
  have hL0 : L ≠ 0 := Nat.ne_zero_of_lt hL
  by_cases ht0 : (t : ℕ) = 0
  · simp_all [rawKey, faceKey]
  · by_cases htL : (t : ℕ) = L
    · simp_all [rawKey, faceKey]
    · simp_all [rawKey, faceKey]

/-- Top and right sides reverse the local coordinate to retain the same
original Z-Q edge ID with the Z endpoint at parameter zero. -/
theorem right_gluing (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (t : Fin (L + 1)) :
    site C L (.face f (Fin.last L, t)) =
      site C L (.zEdge ⟨(C.z f, C.q0 f), C.zq0 f⟩ (Fin.rev t)) := by
  rw [site_eq_iff_key_eq]
  have h0L : (0 : ℕ) ≠ L := ne_of_lt hL
  have hL0 : L ≠ 0 := Nat.ne_zero_of_lt hL
  have ht_le : (t : ℕ) ≤ L := Nat.le_of_lt_succ t.isLt
  by_cases ht0 : (t : ℕ) = 0
  · simp_all [rawKey, faceKey]
  · by_cases htL : (t : ℕ) = L
    · simp_all [rawKey, faceKey]
    · have hs0 : L - (t : ℕ) ≠ 0 := by omega
      have hsL : L - (t : ℕ) ≠ L := by omega
      simp_all [rawKey, faceKey, Fin.val_rev]

theorem top_gluing (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (t : Fin (L + 1)) :
    site C L (.face f (t, Fin.last L)) =
      site C L (.zEdge ⟨(C.z f, C.q1 f), C.zq1 f⟩ (Fin.rev t)) := by
  rw [site_eq_iff_key_eq]
  have h0L : (0 : ℕ) ≠ L := ne_of_lt hL
  have hL0 : L ≠ 0 := Nat.ne_zero_of_lt hL
  have ht_le : (t : ℕ) ≤ L := Nat.le_of_lt_succ t.isLt
  by_cases ht0 : (t : ℕ) = 0
  · simp_all [rawKey, faceKey]
  · by_cases htL : (t : ℕ) = L
    · simp_all [rawKey, faceKey]
    · have hs0 : L - (t : ℕ) ≠ 0 := by omega
      have hsL : L - (t : ℕ) ≠ L := by omega
      simp_all [rawKey, faceKey, Fin.val_rev]

end FractionalDimension.Subdivision
