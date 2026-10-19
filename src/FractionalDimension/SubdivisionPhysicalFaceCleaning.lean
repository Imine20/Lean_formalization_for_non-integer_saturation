import SquareGridCleaning
import FractionalDimension.SubdivisionStabilizerInterior
import FractionalDimension.SubdivisionLiftCycles

/-! Explicit transfer of strict-face grid corrections to the actual glued code. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}
open scoped Classical

/-- The only grid checks used by relative X-sector cleaning. -/
abbrev InteriorXGrid (L : ℕ) :=
  {p : Grid L // StrictInterior p ∧ gridLevel p.1 p.2 = 0}

/-- A named face embeds its strict X checks into the actual physical quotient. -/
def faceInteriorX (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (f : F) (p : InteriorXGrid L) : XSite C L :=
  ⟨site C L (.face f p.val), (level_face_site C L hodd f p.val).trans p.property.2⟩

theorem faceInteriorX_injective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) : Function.Injective (faceInteriorX C L hodd f) := by
  intro p r h
  exact Subtype.ext (face_site_injective C L f (congrArg Subtype.val h))

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Push a grid coefficient function onto actual strict face X checks. -/
noncomputable def faceXCheckExtension (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (c : Grid L → F2) (x : XSite C L) : F2 :=
  ∑ p : InteriorXGrid L, if faceInteriorX C L hodd f p = x then c p.val else 0

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- The extension has its specified coefficient on every strict face check. -/
theorem faceXCheckExtension_apply (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (c : Grid L → F2) (p : InteriorXGrid L) :
    faceXCheckExtension C L hodd f c (faceInteriorX C L hodd f p) = c p.val := by
  classical
  unfold faceXCheckExtension
  simp only [(faceInteriorX_injective C L hodd f).eq_iff]
  simp

/-- A physical boundary is exactly the finite grid sum over the embedded checks. -/
theorem faceXCheckExtension_boundary (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (c : Grid L → F2) (v : QSite C L) :
    (∑ x : XSite C L, HXsub C L x v * faceXCheckExtension C L hodd f c x) =
      ∑ p : InteriorXGrid L, HXsub C L (faceInteriorX C L hodd f p) v * c p.val := by
  classical
  unfold faceXCheckExtension
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [mul_ite]

/-- Strict face checks cannot affect a physical qubit outside that named face. -/
theorem faceXCheckExtension_boundary_outside (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (c : Grid L → F2) (v : QSite C L)
    (hv : ∀ q : Grid L, site C L (.face f q) ≠ v.val) :
    (∑ x : XSite C L, HXsub C L x v * faceXCheckExtension C L hodd f c x) = 0 := by
  classical
  rw [faceXCheckExtension_boundary]
  apply Finset.sum_eq_zero
  intro p _
  have hn : ¬ UnitAdj C L (site C L (.face f p.val)) v.val := by
    intro h
    obtain ⟨q, hq, _⟩ := (interior_unitAdj_iff C L f p.val p.property.1 v.val).mp h
    exact hv q hq
  simp [HXsub, faceInteriorX, hn]

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- On the same face, quotient adjacency from a strict check is grid adjacency. -/
theorem faceInteriorX_adj_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (p : InteriorXGrid L) (q : Grid L) :
    UnitAdj C L (faceInteriorX C L hodd f p).val (site C L (.face f q)) ↔
      gridAdj p.val q := by
  change UnitAdj C L (site C L (.face f p.val)) (site C L (.face f q)) ↔ _
  rw [interior_unitAdj_iff C L f p.val p.property.1]
  constructor
  · rintro ⟨r, hr, hpr⟩
    exact face_site_injective C L f hr ▸ hpr
  · intro hpq
    exact ⟨q, rfl, hpq⟩

/-- The explicit physical stabilizer boundary agrees with grid delta on its face. -/
theorem faceXCheckExtension_boundary_on_face (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (c : Grid L → F2)
    (hc : ∀ p, ¬ (StrictInterior p ∧ gridLevel p.1 p.2 = 0) → c p = 0)
    (v : QSite C L) (q : Grid L) (hv : v.val = site C L (.face f q)) :
    (∑ x : XSite C L, HXsub C L x v * faceXCheckExtension C L hodd f c x) =
      SquareGridCleaning.delta c q := by
  classical
  rw [faceXCheckExtension_boundary]
  have he : (∑ p : InteriorXGrid L,
      HXsub C L (faceInteriorX C L hodd f p) v * c p.val) =
      ∑ p : InteriorXGrid L, if gridAdj p.val q then c p.val else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    unfold HXsub
    rw [hv, faceInteriorX_adj_iff]
    split_ifs <;> simp
  rw [he]
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun p : Grid L => StrictInterior p ∧ gridLevel p.1 p.2 = 0)) (by simp)
    (fun p => if gridAdj p q then c p else 0)]
  rw [Finset.sum_filter]
  unfold SquareGridCleaning.delta
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : StrictInterior p ∧ gridLevel p.1 p.2 = 0
  · simp [hp]
  · simp [hp, hc p hp]

/-- Actual physical coefficient function implementing the proved prefix correction. -/
noncomputable def faceXPrefixCorrection (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : Grid L → F2) : XSite C L → F2 :=
  faceXCheckExtension C L hodd f (SquareGridCleaning.correction w)

theorem faceXPrefixCorrection_boundary_on_face (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : Grid L → F2)
    (v : QSite C L) (q : Grid L) (hv : v.val = site C L (.face f q)) :
    (∑ x : XSite C L, HXsub C L x v * faceXPrefixCorrection C L hodd f w x) =
      SquareGridCleaning.delta (SquareGridCleaning.correction w) q := by
  apply faceXCheckExtension_boundary_on_face C L hodd f
  · intro p hp
    simp [SquareGridCleaning.correction, hp]
  · exact hv


/-- Restrict a physical word to a named grid, with zero at grid check positions. -/
noncomputable def faceQRestriction (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) (q : Grid L) : F2 :=
  if hq : gridLevel q.1 q.2 = 1 then
    w ⟨site C L (.face f q), (level_face_site C L hodd f q).trans hq⟩ else 0

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
theorem faceQRestriction_eq (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (v : QSite C L) (q : Grid L) (hv : v.val = site C L (.face f q)) :
    faceQRestriction C L hodd f w q = w v := by
  have hq : gridLevel q.1 q.2 = 1 := by
    rw [← level_face_site C L hodd f q, ← hv]
    exact v.property
  simp only [faceQRestriction, hq, ↓reduceDIte]
  congr 1
  exact Subtype.ext hv.symm

/-- A Z grid check has data neighbors, as required by the physical row sum. -/
theorem gridAdj_two_level_one {L : ℕ} (r q : Grid L)
    (hr : gridLevel r.1 r.2 = 2) (h : gridAdj r q) : gridLevel q.1 q.2 = 1 := by
  have hp := (gridLevel_two_iff _ _).mp hr
  apply (gridLevel_one_iff _ _).mpr
  simp only [gridAdj, near, Fin.ext_iff] at h
  omega

/-- The actual Z syndrome at a strict face check is the same finite grid syndrome. -/
theorem faceQRestriction_Z_syndrome (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (r : Grid L) (hr : StrictInterior r) (hz : gridLevel r.1 r.2 = 2) :
    (∑ q : Grid L, if gridAdj r q then faceQRestriction C L hodd f w q else 0) =
      ∑ v : QSite C L,
        HZsub C L ⟨site C L (.face f r), (level_face_site C L hodd f r).trans hz⟩ v * w v := by
  classical
  rw [subZ_row_sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q hq =>
    (⟨site C L (.face f q), (level_face_site C L hodd f q).trans
      (gridAdj_two_level_one r q hz (Finset.mem_filter.mp hq).2)⟩ : QSite C L)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨.face f r, .face f q, rfl, rfl, rfl, (Finset.mem_filter.mp hq).2⟩
  · intro q hq s hs heq
    exact face_site_injective C L f (congrArg Subtype.val heq)
  · intro v hv
    obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr v.val).mp
      (Finset.mem_filter.mp hv).2
    have hqm : q ∈ Finset.univ.filter (gridAdj r) := by simp [hrq]
    exact ⟨q, hqm, Subtype.ext hq⟩
  · intro q hq
    apply faceQRestriction_eq
    rfl

/-- A physical X cycle with empty X sides satisfies the explicit local hypotheses. -/
theorem faceQRestriction_admissible (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hb : ∀ (v : QSite C L) (q : Grid L), v.val = site C L (.face f q) →
      ((q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0) → w v = 0) :
    SquareGridCleaning.Admissible (faceQRestriction C L hodd f w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp [faceQRestriction, hq]
  · intro q hq
    unfold faceQRestriction
    split_ifs with hd
    · exact hb _ q rfl hq
    · rfl
  · intro r hr hz
    rw [faceQRestriction_Z_syndrome C L hodd f w r hr hz]
    exact hw _

/-- Relative cleaning cancels the physical word at every strict face-interior qubit. -/
theorem faceXPrefixCorrection_cleans_interior (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hb : ∀ (v : QSite C L) (q : Grid L), v.val = site C L (.face f q) →
      ((q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0) → w v = 0)
    (v : QSite C L) (q : Grid L) (hq : StrictInterior q)
    (hv : v.val = site C L (.face f q)) :
    w v + (∑ x : XSite C L,
      HXsub C L x v * faceXPrefixCorrection C L hodd f (faceQRestriction C L hodd f w) x) = 0 := by
  rw [faceXPrefixCorrection_boundary_on_face C L hodd f _ v q hv]
  rw [← faceQRestriction_eq C L hodd f w v q hv]
  exact SquareGridCleaning.strict_interior_cleaned hodd _
    (faceQRestriction_admissible C L hodd f w hw hb) q hq
end Finite
end FractionalDimension.Subdivision