import FractionalDimension.SubdivisionRelativeNormalForm
import LLWHCloud_Rectangle_Grid

/-! Actual internal potential gradients in an original X-check cone. -/
namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*}

/-- For data below both Z sides, every X neighbor is represented in the same
named face, including data on its glued X sides. -/
theorem face_Xneighbors_below_Zsides (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (q : Grid L)
    (hu : (q.1 : ℕ) < L) (hv : (q.2 : ℕ) < L)
    (hd : gridLevel q.1 q.2 = 1) (x : XSite C L) :
    UnitAdj C L (site C L (.face f q)) x.val ↔
      ∃ p : Grid L, site C L (.face f p) = x.val ∧ gridAdj q p := by
  constructor
  · intro ha
    have hL : 0 < L := by omega
    by_cases hu0 : (q.1 : ℕ) = 0
    · have hto : (q.2 : ℕ)%2=1 := by
        have hp := (gridLevel_one_iff _ _).mp hd
        omega
      let e : XEdge C := ⟨(C.x f, C.q1 f), C.xq1 f⟩
      have hq : q = (0,q.2) := Prod.ext (Fin.ext hu0) rfl
      have hs : site C L (.face f q) = site C L (.xEdge e q.2) := by
        rw [hq]; exact left_gluing C L hL f q.2
      rw [hs] at ha
      rcases (xEdge_unitAdj_iff C L hL e q.2 (by omega) hv x.val).mp ha with h | h | h
      · obtain ⟨t,ht,hx⟩ := h
        refine ⟨(0,t), (left_gluing C L hL f t).trans hx.symm, ?_⟩
        rw [hq]
        exact Or.inr ⟨rfl,ht⟩
      · obtain ⟨g,_,_,hx⟩ := h
        have hz : level C L x.val = 2 := by
          rw [hx, level_face_site C L hodd]
          simp [gridLevel, hto, firstStep]
        have := x.property
        omega
      · obtain ⟨g,_,_,hx⟩ := h
        have hz : level C L x.val = 2 := by
          rw [hx, level_face_site C L hodd]
          simp [gridLevel, hto, firstStep]
        have := x.property
        omega
    by_cases hv0 : (q.2 : ℕ) = 0
    · have hto : (q.1 : ℕ)%2=1 := by
        have hp := (gridLevel_one_iff _ _).mp hd
        omega
      let e : XEdge C := ⟨(C.x f, C.q0 f), C.xq0 f⟩
      have hq : q = (q.1,0) := Prod.ext rfl (Fin.ext hv0)
      have hs : site C L (.face f q) = site C L (.xEdge e q.1) := by
        rw [hq]; exact bottom_gluing C L hL f q.1
      rw [hs] at ha
      rcases (xEdge_unitAdj_iff C L hL e q.1 (by omega) hu x.val).mp ha with h | h | h
      · obtain ⟨t,ht,hx⟩ := h
        refine ⟨(t,0), (bottom_gluing C L hL f t).trans hx.symm, ?_⟩
        rw [hq]
        exact Or.inl ⟨ht,rfl⟩
      · obtain ⟨g,_,_,hx⟩ := h
        have hz : level C L x.val = 2 := by
          rw [hx, level_face_site C L hodd]
          simp [gridLevel, hto, firstStep]
        have := x.property
        omega
      · obtain ⟨g,_,_,hx⟩ := h
        have hz : level C L x.val = 2 := by
          rw [hx, level_face_site C L hodd]
          simp [gridLevel, hto, firstStep]
        have := x.property
        omega
    exact (interior_unitAdj_iff C L f q
      ⟨by omega,hu,by omega,hv⟩ x.val).mp ha
  · rintro ⟨p,hp,hqp⟩
    exact ⟨.face f q,.face f p,rfl,hp,rfl,hqp⟩

/-- Pull back an arbitrary actual X-check coefficient vector to all even-even
checks of one face and extend by zero on every other grid level. -/
noncomputable def faceXRestriction (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (a : XSite C L → F2) (p : Grid L) : F2 :=
  if hp : gridLevel p.1 p.2 = 0 then
    a ⟨site C L (.face f p), (level_face_site C L hodd f p).trans hp⟩ else 0

theorem faceXRestriction_eq (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (a : XSite C L → F2)
    (x : XSite C L) (p : Grid L) (hx : x.val = site C L (.face f p)) :
    faceXRestriction C L hodd f a p = a x := by
  have hp : gridLevel p.1 p.2 = 0 := by
    rw [← level_face_site C L hodd f p, ← hx]
    exact x.property
  simp only [faceXRestriction,hp,↓reduceDIte]
  congr 1
  exact Subtype.ext hx.symm

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Every internal rectangle gradient is the genuine deduplicated physical
boundary; no face-multiplicity XOR or local-neighbor hypothesis is used. -/
theorem faceXRestriction_delta_internal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (a : XSite C L → F2)
    (v : QSite C L) (q : Grid L) (hq : v.val = site C L (.face f q))
    (hu : (q.1 : ℕ) < L) (hv : (q.2 : ℕ) < L) :
    (∑ x : XSite C L, HXsub C L x v * a x) =
      SquareGridCleaning.delta (faceXRestriction C L hodd f a) q := by
  classical
  have hd : gridLevel q.1 q.2 = 1 := by
    rw [← level_face_site C L hodd f q, ← hq]
    exact v.property
  have hcol : (∑ x : XSite C L, HXsub C L x v * a x) =
      ∑ x ∈ Finset.univ.filter (fun x : XSite C L => UnitAdj C L x.val v.val), a x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : UnitAdj C L x.val v.val <;> simp [HXsub,hx]
  rw [hcol]
  symm
  calc
    _ = ∑ p ∈ gridNeighborsAtLevel q 0, faceXRestriction C L hodd f a p := by
      unfold SquareGridCleaning.delta gridNeighborsAtLevel
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : gridLevel p.1 p.2 = 0
      · simp only [hp, and_true]
        simp only [SquareGridCleaning.gridAdj_symm p q]
      · simp [faceXRestriction,hp]
    _ = _ := by
      refine Finset.sum_bij (fun p hp =>
        (⟨site C L (.face f p), (level_face_site C L hodd f p).trans
          (Finset.mem_filter.mp hp).2.2⟩ : XSite C L)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq]
        apply unitAdj_symm
        exact ⟨.face f q,.face f p,rfl,rfl,rfl,(Finset.mem_filter.mp hp).2.1⟩
      · intro p hp r hr heq
        exact face_site_injective C L f (congrArg Subtype.val heq)
      · intro x hx
        have ha : UnitAdj C L (site C L (.face f q)) x.val := by
          rw [← hq]
          exact unitAdj_symm C L (Finset.mem_filter.mp hx).2
        obtain ⟨p,hp,hqp⟩ := (face_Xneighbors_below_Zsides C L hodd f q hu hv hd x).mp ha
        have hl : gridLevel p.1 p.2 = 0 := by
          rw [← level_face_site C L hodd f p, hp]
          exact x.property
        have hpm : p ∈ gridNeighborsAtLevel q 0 := by simp [gridNeighborsAtLevel,hqp,hl]
        exact ⟨p,hpm,Subtype.ext hp⟩
      · intro p hp
        exact faceXRestriction_eq C L hodd f a _ p rfl

end Finite
end FractionalDimension.Subdivision