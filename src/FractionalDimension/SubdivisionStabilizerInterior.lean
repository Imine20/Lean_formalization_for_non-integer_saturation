import FractionalDimension.SubdivisionStabilizerLift
import FractionalDimension.SubdivisionNormalForms

/-! Face-interior part of the actual outer-to-middle chain identity. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def interiorPrev {L : ℕ} (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) : Fin (L + 1) :=
  ⟨(t : ℕ) - 1, by have := t.isLt; omega⟩

def interiorNext {L : ℕ} (t : Fin (L + 1)) (htL : (t : ℕ) < L) : Fin (L + 1) :=
  ⟨(t : ℕ) + 1, by omega⟩

theorem interiorPrev_ne_next {L : ℕ} (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
    interiorPrev t ht0 ≠ interiorNext t htL := by
  intro h
  have hv := congrArg Fin.val h
  simp only [interiorPrev, interiorNext] at hv
  omega

theorem gridLevel_one_iff (u v : ℕ) :
    gridLevel u v = 1 ↔
      (u % 2 = 0 ∧ v % 2 = 1) ∨ (u % 2 = 1 ∧ v % 2 = 0) := by
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [gridLevel, hu, hv]

noncomputable def gridNeighborsAtLevel {L : ℕ} (p : Grid L) (a : ℕ) : Finset (Grid L) := by
  classical
  exact Finset.univ.filter (fun q => gridAdj p q ∧ gridLevel q.1 q.2 = a)

theorem gridNeighborsAtLevel_0_eq {L : ℕ} (p : Grid L) (hp : StrictInterior p)
    (hdata : gridLevel p.1 p.2 = 1) :
    gridNeighborsAtLevel p 0 = if (p.1 : ℕ) % 2 = 0 then
      {(p.1, interiorPrev p.2 hp.2.2.1), (p.1, interiorNext p.2 hp.2.2.2)} else {(interiorPrev p.1 hp.1, p.2), (interiorNext p.1 hp.2.1, p.2)} := by
  classical
  have hpar := (gridLevel_one_iff _ _).mp hdata
  have hp0 := hp.1
  have hp1 := hp.2.2.1
  ext q
  by_cases heven : (p.1 : ℕ) % 2 = 0
  all_goals
    simp only [gridNeighborsAtLevel, Finset.mem_filter, Finset.mem_univ, true_and,
      heven, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
      gridLevel_zero_iff, interiorPrev, interiorNext, gridAdj, near]
    omega

theorem gridNeighborsAtLevel_2_eq {L : ℕ} (p : Grid L) (hp : StrictInterior p)
    (hdata : gridLevel p.1 p.2 = 1) :
    gridNeighborsAtLevel p 2 = if (p.1 : ℕ) % 2 = 0 then
      {(interiorPrev p.1 hp.1, p.2), (interiorNext p.1 hp.2.1, p.2)} else {(p.1, interiorPrev p.2 hp.2.2.1), (p.1, interiorNext p.2 hp.2.2.2)} := by
  classical
  have hpar := (gridLevel_one_iff _ _).mp hdata
  have hp0 := hp.1
  have hp1 := hp.2.2.1
  ext q
  by_cases heven : (p.1 : ℕ) % 2 = 0
  all_goals
    simp only [gridNeighborsAtLevel, Finset.mem_filter, Finset.mem_univ, true_and,
      heven, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
      gridLevel_two_iff, interiorPrev, interiorNext, gridAdj, near]
    omega

/-- A strict data point has exactly two checks of each CSS color in its own grid. -/
theorem gridNeighborsAtLevel_card_two {L : ℕ} (p : Grid L) (hp : StrictInterior p)
    (hdata : gridLevel p.1 p.2 = 1) (a : ℕ) (ha : a = 0 ∨ a = 2) :
    (gridNeighborsAtLevel p a).card = 2 := by
  classical
  rcases ha with rfl | rfl
  · rw [gridNeighborsAtLevel_0_eq p hp hdata]
    split_ifs <;> simp [interiorPrev_ne_next]
  · rw [gridNeighborsAtLevel_2_eq p hp hdata]
    split_ifs <;> simp [interiorPrev_ne_next]

open scoped Classical
section FiniteInterior
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Actual physical checks adjacent to one data vertex, at one specified color. -/
noncomputable def checkNeighborsAtLevel (C : TannerSquares X Q Z F) (L : ℕ)
    (v : QSite C L) (a : ℕ) : Finset {x : Site C L // level C L x = a} := by
  classical
  exact Finset.univ.filter (fun x => UnitAdj C L x.val v.val)

/-- Interior locality and face injectivity transfer this finite neighbor count
exactly, including checks on glued sides. -/
theorem checkNeighborsAtLevel_card_eq_grid (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (v : QSite C L) (f : F) (p : Grid L)
    (hp : StrictInterior p) (hv : v.val = site C L (.face f p)) (a : ℕ) :
    (checkNeighborsAtLevel C L v a).card = (gridNeighborsAtLevel p a).card := by
  classical
  symm
  refine Finset.card_bij (fun q hq =>
    (⟨site C L (.face f q), (level_face_site C L hodd f q).trans
      (Finset.mem_filter.mp hq).2.2⟩ : {x : Site C L // level C L x = a})) ?_ ?_ ?_
  · intro q hq
    simp only [checkNeighborsAtLevel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hv]
    apply unitAdj_symm
    exact ⟨.face f p, .face f q, rfl, rfl, rfl, (Finset.mem_filter.mp hq).2.1⟩
  · intro q hq r hr heq
    exact face_site_injective C L f (congrArg Subtype.val heq)
  · intro x hx
    have hxv : UnitAdj C L x.val v.val := (Finset.mem_filter.mp hx).2
    rw [hv] at hxv
    obtain ⟨q, hq, hpq⟩ := (interior_unitAdj_iff C L f p hp x.val).mp (unitAdj_symm C L hxv)
    have hlev : gridLevel q.1 q.2 = a := by
      rw [← level_face_site C L hodd f q, hq]
      exact x.property
    have hqm : q ∈ gridNeighborsAtLevel p a := by simp [gridNeighborsAtLevel, hpq, hlev]
    exact ⟨q, hqm, Subtype.ext hq⟩

/-- At a true strict-interior physical data point, the two X neighbors carry
one common original coefficient, so their binary contributions cancel. -/
theorem interior_liftChecksX_sum_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : X → F2) (v : QSite C L) (f : F) (p : Grid L)
    (hp : StrictInterior p) (hv : v.val = site C L (.face f p)) :
    (∑ a : XSite C L, HXsub C L a v * liftChecksX C L c a) = 0 := by
  classical
  have hdata : gridLevel p.1 p.2 = 1 := by
    rw [← level_face_site C L hodd f p, ← hv]
    exact v.property
  have hcard : (checkNeighborsAtLevel C L v 0).card = 2 := by
    rw [checkNeighborsAtLevel_card_eq_grid C L hodd v f p hp hv]
    exact gridNeighborsAtLevel_card_two p hp hdata 0 (by simp)
  have hcoeff (a : XSite C L) (ha : a ∈ checkNeighborsAtLevel C L v 0) :
      liftChecksX C L c a = c (C.x f) := by
    have hav : UnitAdj C L a.val v.val := (Finset.mem_filter.mp ha).2
    rw [hv] at hav
    obtain ⟨q, hq, hpq⟩ := (interior_unitAdj_iff C L f p hp a.val).mp (unitAdj_symm C L hav)
    exact liftChecksX_face C L hodd c a f q hq.symm
  calc
    _ = ∑ a ∈ checkNeighborsAtLevel C L v 0, liftChecksX C L c a := by
      simp only [checkNeighborsAtLevel, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : UnitAdj C L a.val v.val <;> simp [HXsub, ha]
    _ = ∑ _a ∈ checkNeighborsAtLevel C L v 0, c (C.x f) :=
      Finset.sum_congr rfl hcoeff
    _ = c (C.x f) + c (C.x f) := by rw [Finset.sum_const, hcard, two_nsmul]
    _ = 0 := CharTwo.add_self_eq_zero _

/-- At a true strict-interior physical data point, the two Z neighbors carry
one common original coefficient, so their binary contributions cancel. -/
theorem interior_liftChecksZ_sum_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : Z → F2) (v : QSite C L) (f : F) (p : Grid L)
    (hp : StrictInterior p) (hv : v.val = site C L (.face f p)) :
    (∑ a : ZSite C L, HZsub C L a v * liftChecksZ C L c a) = 0 := by
  classical
  have hdata : gridLevel p.1 p.2 = 1 := by
    rw [← level_face_site C L hodd f p, ← hv]
    exact v.property
  have hcard : (checkNeighborsAtLevel C L v 2).card = 2 := by
    rw [checkNeighborsAtLevel_card_eq_grid C L hodd v f p hp hv]
    exact gridNeighborsAtLevel_card_two p hp hdata 2 (by simp)
  have hcoeff (a : ZSite C L) (ha : a ∈ checkNeighborsAtLevel C L v 2) :
      liftChecksZ C L c a = c (C.z f) := by
    have hav : UnitAdj C L a.val v.val := (Finset.mem_filter.mp ha).2
    rw [hv] at hav
    obtain ⟨q, hq, hpq⟩ := (interior_unitAdj_iff C L f p hp a.val).mp (unitAdj_symm C L hav)
    exact liftChecksZ_face C L hodd c a f q hq.symm
  calc
    _ = ∑ a ∈ checkNeighborsAtLevel C L v 2, liftChecksZ C L c a := by
      simp only [checkNeighborsAtLevel, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : UnitAdj C L a.val v.val <;> simp [HZsub, ha]
    _ = ∑ _a ∈ checkNeighborsAtLevel C L v 2, c (C.z f) :=
      Finset.sum_congr rfl hcoeff
    _ = c (C.z f) + c (C.z f) := by rw [Finset.sum_const, hcard, two_nsmul]
    _ = 0 := CharTwo.add_self_eq_zero _

end FiniteInterior
end FractionalDimension.Subdivision
