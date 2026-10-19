import FractionalDimension.SubdivisionPotentialGrid
import FractionalDimension.SubdivisionQubitNeighbors
import FractionalDimension.SubdivisionQubitCount

namespace FractionalDimension.Subdivision.PhysicalTraceBoundary
open Subdivision RectangleTrace SquareGridCleaning
open scoped BigOperators Classical
variable {X Q Z F : Type*}

/-- Canonical physical external data, with no face-copy multiplicity. -/
def XExternal (C : TannerSquares X Q Z F) (L : ℕ) (v : QSite C L) : Prop :=
  match siteKey C L v.val with
  | .oldQ _ => True
  | .zEdge _ _ _ => True
  | _ => False

theorem XExternal_iff_liftRegion (C : TannerSquares X Q Z F) (L : ℕ)
    (v : QSite C L) : XExternal C L v ↔ ∃ q : Q, v ∈ xLiftRegion C L q := by
  cases hk : siteKey C L v.val <;> simp [XExternal,xLiftRegion,hk]

def faceBoundarySite (C : TannerSquares X Q Z F) (m : ℕ) (f : F)
    (s : Fin (m+1) ⊕ Fin (m+1)) : QSite C (2*m+1) :=
  ⟨site C (2*m+1) (.face f (RectangleTrace.boundary s)), by
    rw [level_face_site C (2*m+1) (by omega)]
    cases s <;> simp [RectangleTrace.boundary, boundaryH, boundaryV, gridLevel, Nat.add_mod]⟩

/-- Every physical X-neighbor of external data is a single face trace check. -/
theorem oldQ_neighbor (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (q : Q) (x : XSite C (2*m+1))
    (ha : UnitAdj C (2*m+1) (site C (2*m+1) (.oldQ q)) x.val) :
    ∃ (f : F) (s : Fin (m+1) ⊕ Fin (m+1)),
      (faceBoundarySite C m f s).val = site C (2*m+1) (.oldQ q) ∧
      ∀ a : XSite C (2*m+1) → F2,
        RectangleTrace.trace (faceCheckPotential C m f a) s = a x := by
  have hL : 0 < 2*m+1 := by omega
  rcases (oldQ_unitAdj_iff C (2*m+1) hL q x.val).mp ha with
    ⟨e,hq,hx⟩ | ⟨e,_,hx⟩
  · obtain ⟨f,hf | hf⟩ := hcover e
    · have he : e = ⟨(C.x f,C.q0 f),C.xq0 f⟩ := Subtype.ext hf
      subst e
      refine ⟨f,.inl 0,?_,?_⟩
      · change site C (2*m+1) (.face f (Fin.last _,0)) = _
        apply (site_eq_iff_key_eq C _ _ _).mpr
        simpa [rawKey, faceKey] using hq
      · intro a
        change a (faceCheckSite C m f (Fin.last m,0)) = a x
        apply congrArg a
        apply Subtype.ext
        rw [hx]
        change site C (2*m+1) (.face f (checkEmbed m (Fin.last m,0))) = _
        have hp : checkEmbed m (Fin.last m,0) = (lastStep (2*m+1) hL,0) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [checkEmbed,lastStep,firstStep,Fin.val_rev]
        rw [hp]
        exact bottom_gluing C _ hL f _
    · have he : e = ⟨(C.x f,C.q1 f),C.xq1 f⟩ := Subtype.ext hf
      subst e
      refine ⟨f,.inr 0,?_,?_⟩
      · change site C (2*m+1) (.face f (0,Fin.last _)) = _
        apply (site_eq_iff_key_eq C _ _ _).mpr
        simpa [rawKey, faceKey] using hq
      · intro a
        change a (faceCheckSite C m f (0,Fin.last m)) = a x
        apply congrArg a
        apply Subtype.ext
        rw [hx]
        change site C (2*m+1) (.face f (checkEmbed m (0,Fin.last m))) = _
        have hp : checkEmbed m (0,Fin.last m) = (0,lastStep (2*m+1) hL) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [checkEmbed,lastStep,firstStep,Fin.val_rev]
        rw [hp]
        exact left_gluing C _ hL f _
  · have hz := x.property
    rw [hx] at hz
    simp only [level_site,rawKey] at hz
    split_ifs at hz <;> simp_all [keyLevel]
    split_ifs at hz

theorem zEdge_neighbor (C : TannerSquares X Q Z F) (m : ℕ)
    (e : ZEdge C) (t : Fin (2*m+1+1)) (ht0 : 0 < t.val)
    (htL : t.val < 2*m+1) (htodd : t.val % 2 = 1)
    (x : XSite C (2*m+1))
    (ha : UnitAdj C (2*m+1) (site C (2*m+1) (.zEdge e t)) x.val) :
    ∃ (f : F) (s : Fin (m+1) ⊕ Fin (m+1)),
      (faceBoundarySite C m f s).val = site C (2*m+1) (.zEdge e t) ∧
      ∀ a : XSite C (2*m+1) → F2,
        RectangleTrace.trace (faceCheckPotential C m f a) s = a x := by
  have hL : 0 < 2*m+1 := by omega
  let k : Fin (m+1) := ⟨(2*m+1-t.val)/2,by omega⟩
  have hk : 2*k.val = 2*m+1-t.val := by dsimp [k]; omega
  have hr : (⟨2*k.val, by have := k.isLt; omega⟩ : Fin (2*m+1+1)) = Fin.rev t := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rcases (zEdge_unitAdj_iff C (2*m+1) hL e t ht0 htL x.val).mp ha with
    ⟨s,hts,hx⟩ | ⟨f,hz,hq,hx⟩ | ⟨f,hz,hq,hx⟩
  · have hseven : s.val % 2 = 0 := by unfold near at hts; omega
    have hl := x.property
    rw [hx] at hl
    simp only [level_site,rawKey] at hl
    split_ifs at hl <;> simp_all [keyLevel]
  · have he : (⟨(C.z f,C.q0 f),C.zq0 f⟩ : ZEdge C) = e :=
      Subtype.ext (Prod.ext hz hq)
    refine ⟨f,.inl k,?_,?_⟩
    · change site C (2*m+1) (.face f (Fin.last _,⟨2*k.val,_⟩)) = _
      rw [right_gluing C _ hL f,hr,Fin.rev_rev,he]
    · intro a
      change a (faceCheckSite C m f (Fin.last m,k)) = a x
      apply congrArg a
      apply Subtype.ext
      rw [hx]
      change site C (2*m+1) (.face f (checkEmbed m (Fin.last m,k))) = _
      congr 2
      apply Prod.ext
      · apply Fin.ext
        simp [checkEmbed,Fin.val_rev,firstStep]
      · exact hr
  · have he : (⟨(C.z f,C.q1 f),C.zq1 f⟩ : ZEdge C) = e :=
      Subtype.ext (Prod.ext hz hq)
    refine ⟨f,.inr k,?_,?_⟩
    · change site C (2*m+1) (.face f (⟨2*k.val,_⟩,Fin.last _)) = _
      rw [top_gluing C _ hL f,hr,Fin.rev_rev,he]
    · intro a
      change a (faceCheckSite C m f (k,Fin.last m)) = a x
      apply congrArg a
      apply Subtype.ext
      rw [hx]
      change site C (2*m+1) (.face f (checkEmbed m (k,Fin.last m))) = _
      congr 2
      apply Prod.ext
      · exact hr
      · apply Fin.ext
        simp [checkEmbed,Fin.val_rev,firstStep]

/-- Canonical normal forms expose only old data or strict Z chains externally. -/
theorem external_cases (C : TannerSquares X Q Z F) (m : ℕ)
    (v : QSite C (2*m+1)) (hv : XExternal C (2*m+1) v) :
    (∃ q : Q, v.val = site C (2*m+1) (.oldQ q)) ∨
    (∃ (e : ZEdge C) (t : Fin (2*m+1+1)),
      0 < t.val ∧ t.val < 2*m+1 ∧ t.val % 2 = 1 ∧
      v.val = site C (2*m+1) (.zEdge e t)) := by
  rcases v with ⟨v,hlevel⟩
  cases site_normalForm C (2*m+1) (by omega) v with
  | oldX x => simp [XExternal,siteKey_site,rawKey] at hv
  | oldQ q => exact Or.inl ⟨q,rfl⟩
  | oldZ z => simp [XExternal,siteKey_site,rawKey] at hv
  | xEdge e t ht0 htL =>
    simp [XExternal,siteKey_site,rawKey,ne_of_gt ht0,ne_of_lt htL] at hv
  | zEdge e t ht0 htL =>
    right
    refine ⟨e,t,ht0,htL,?_,rfl⟩
    simp only [level_site,rawKey,ne_of_gt ht0,ne_of_lt htL,↓reduceIte,keyLevel] at hlevel
    split_ifs at hlevel <;> omega
  | interior f p hp =>
    have hk := strict_interior_key C (2*m+1) f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
    simp only [XExternal,siteKey_site] at hv
    change (match rawKey C (2*m+1) (.face f p) with
      | .oldQ _ => True | .zEdge _ _ _ => True | _ => False) at hv
    change (match faceKey C (2*m+1) f p.1 p.2 with
      | .oldQ _ => True | .zEdge _ _ _ => True | _ => False) at hv
    rw [hk] at hv
    exact hv.elim

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

noncomputable def boundary (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (v : QSite C (2*m+1)) : F2 :=
  ∑ x : XSite C (2*m+1), HXsub C (2*m+1) x v * a x

/-- A nonzero deduplicated boundary has an actual nonzero check neighbor. -/
theorem nonzero_neighbor (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (v : QSite C (2*m+1))
    (hv : boundary C m a v ≠ 0) :
    ∃ x : XSite C (2*m+1), UnitAdj C (2*m+1) v.val x.val ∧ a x ≠ 0 := by
  classical
  by_contra hn
  apply hv
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : UnitAdj C (2*m+1) x.val v.val
  · have hz : a x = 0 := by
      by_contra h
      exact hn ⟨x,unitAdj_symm C _ hx,h⟩
    simp [hz]
  · simp [HXsub,hx]

/-- Actual physical support witness; face traces are not XORed. -/
theorem external_support_witness (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (a : XSite C (2*m+1) → F2) (v : QSite C (2*m+1))
    (hext : XExternal C (2*m+1) v) (hv : boundary C m a v ≠ 0) :
    ∃ fs : F × (Fin (m+1) ⊕ Fin (m+1)),
      faceBoundarySite C m fs.1 fs.2 = v ∧
      RectangleTrace.trace (faceCheckPotential C m fs.1 a) fs.2 ≠ 0 := by
  obtain ⟨x,hx,hax⟩ := nonzero_neighbor C m a v hv
  rcases external_cases C m v hext with ⟨q,hq⟩ | ⟨e,t,ht0,htL,htodd,ht⟩
  · rw [hq] at hx
    obtain ⟨f,s,hs,ha⟩ := oldQ_neighbor C m hcover q x hx
    exact ⟨(f,s),Subtype.ext (hs.trans hq.symm),by rw [ha]; exact hax⟩
  · rw [ht] at hx
    obtain ⟨f,s,hs,ha⟩ := zEdge_neighbor C m e t ht0 htL htodd x hx
    exact ⟨(f,s),Subtype.ext (hs.trans ht.symm),by rw [ha]; exact hax⟩

/-- Natural count constant one, on actual deduplicated physical qubits. -/
theorem external_weight_le_trace (C : TannerSquares X Q Z F) (m : ℕ)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (a : XSite C (2*m+1) → F2) :
    weight (fun v => if XExternal C (2*m+1) v then boundary C m a v else 0) ≤
      weight (fun fs : F × (Fin (m+1) ⊕ Fin (m+1)) =>
        RectangleTrace.trace (faceCheckPotential C m fs.1 a) fs.2) := by
  classical
  unfold weight
  apply le_trans (Finset.card_le_card (t :=
    (support (fun fs : F × (Fin (m+1) ⊕ Fin (m+1)) =>
      RectangleTrace.trace (faceCheckPotential C m fs.1 a) fs.2)).image
        (fun fs => faceBoundarySite C m fs.1 fs.2)) ?_)
    (Finset.card_image_le)
  intro v hv
  have hv' : (if XExternal C (2*m+1) v then boundary C m a v else 0) ≠ 0 := by
    simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using hv
  have hext : XExternal C (2*m+1) v := by
    by_contra h
    simp [h] at hv'
  have hn : boundary C m a v ≠ 0 := by simpa [hext] using hv'
  obtain ⟨fs,hfs,hnz⟩ := external_support_witness C m hcover a v hext hn
  apply Finset.mem_image.mpr
  exact ⟨fs,by simpa [support] using hnz,hfs⟩

end Finite
end FractionalDimension.Subdivision.PhysicalTraceBoundary
