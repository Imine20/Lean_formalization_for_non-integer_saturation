import FractionalDimension.SurjectivePhysicalPlacement
import FractionalDimension.SubdivisionQubitCount

/-!
# Actual physical data admits genuine named face-grid representatives

This uses the existing exact QSite normal-form equivalence. Original data,
shared X/Z spokes, and strict interiors are represented by actual mixed-parity
face grid points whenever the original named faces cover those incidences.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open Subdivision TannerPlacement

abbrev DataGrid (L : ℕ) := {p : Grid L // (p.1.val+p.2.val)%2=1}

noncomputable def faceDataMap {X Q Z F : Type*} (C : TannerSquares X Q Z F)
    (L : ℕ) (hodd : L%2=1) (fp : F × DataGrid L) : QSite C L :=
  faceDataSite C L hodd fp.1 fp.2.val fp.2.property

/-- Coverage of old data and original incidence edges is enough; no quotient
representation or physical-fiber hypothesis is assumed. -/
theorem faceDataMap_surjective {X Q Z F : Type*} (C : TannerSquares X Q Z F)
    (L : ℕ) (hodd : L%2=1)
    (hOld : ∀ q : Q, ∃ f : F, C.q0 f=q ∨ C.q1 f=q)
    (hEdge : FaceEdgeCovered C) : Function.Surjective (faceDataMap C L hodd) := by
  intro q
  have hL : 0<L := by omega
  obtain ⟨normal,hnormal⟩ := qCountSite_surjective C L hodd q
  rcases normal with old | ⟨e,t⟩ | ⟨e,t⟩ | ⟨f,p⟩
  · obtain ⟨f,hf | hf⟩ := hOld old
    · let p : Grid L := (Fin.last L,0)
      have hmix : (p.1.val+p.2.val)%2=1 := by simpa only [p,Fin.val_last,Fin.val_zero,Nat.add_zero] using hodd
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      apply (site_eq_iff_key_eq C L _ _).mpr
      simp [p,qCountRaw,rawKey,faceKey,hf,ne_of_gt hL]
    · let p : Grid L := (0,Fin.last L)
      have hmix : (p.1.val+p.2.val)%2=1 := by simpa only [p,Fin.val_last,Fin.val_zero,Nat.zero_add] using hodd
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      apply (site_eq_iff_key_eq C L _ _).mpr
      simp [p,qCountRaw,rawKey,faceKey,hf,ne_of_gt hL,ne_of_lt hL]
  · obtain ⟨f,hf | hf⟩ := hEdge.1 e
    · let p : Grid L := (t.val,0)
      have hmix : (p.1.val+p.2.val)%2=1 := by simpa only [p,Fin.val_zero,Nat.add_zero] using t.property.2.2
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      change site C L (.face f (t.val,0)) = site C L (.xEdge e t.val)
      rw [bottom_gluing C L hL]
      have he : (⟨(C.x f,C.q0 f),C.xq0 f⟩ : XEdge C) = e := Subtype.ext hf.symm
      rw [he]
    · let p : Grid L := (0,t.val)
      have hmix : (p.1.val+p.2.val)%2=1 := by simpa only [p,Fin.val_zero,Nat.zero_add] using t.property.2.2
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      change site C L (.face f (0,t.val)) = site C L (.xEdge e t.val)
      rw [left_gluing C L hL]
      have he : (⟨(C.x f,C.q1 f),C.xq1 f⟩ : XEdge C) = e := Subtype.ext hf.symm
      rw [he]
  · obtain ⟨f,hf | hf⟩ := hEdge.2 e
    · let p : Grid L := (Fin.last L,Fin.rev t.val)
      have hmix : (p.1.val+p.2.val)%2=1 := by
        have ht := t.property.2.2
        have hb := t.val.isLt
        dsimp [p]
        try simp only [Fin.val_last,Fin.val_rev]
        omega
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      change site C L (.face f (Fin.last L,Fin.rev t.val)) = site C L (.zEdge e t.val)
      rw [right_gluing C L hL]
      have he : (⟨(C.z f,C.q0 f),C.zq0 f⟩ : ZEdge C) = e := Subtype.ext hf.symm
      simp only [he,Fin.rev_rev]
    · let p : Grid L := (Fin.rev t.val,Fin.last L)
      have hmix : (p.1.val+p.2.val)%2=1 := by
        have ht := t.property.2.2
        have hb := t.val.isLt
        dsimp [p]
        try simp only [Fin.val_last,Fin.val_rev]
        omega
      refine ⟨(f,⟨p,hmix⟩),?_⟩
      apply Eq.trans _ hnormal
      apply Subtype.ext
      change site C L (.face f (Fin.rev t.val,Fin.last L)) = site C L (.zEdge e t.val)
      rw [top_gluing C L hL]
      have he : (⟨(C.z f,C.q1 f),C.zq1 f⟩ : ZEdge C) = e := Subtype.ext hf.symm
      simp only [he,Fin.rev_rev]
  · let grid := countInteriorGrid p
    have hmix : (grid.1.val+grid.2.val)%2=1 := by
      have h := countInteriorGrid_level p
      change gridLevel grid.1.val grid.2.val=1 at h
      unfold gridLevel at h
      split_ifs at h <;> omega
    refine ⟨(f,⟨grid,hmix⟩),?_⟩
    apply Eq.trans _ hnormal
    apply Subtype.ext
    rfl

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.faceDataMap_surjective