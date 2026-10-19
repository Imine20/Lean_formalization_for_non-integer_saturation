import SquareGridCleaningBounds

namespace FractionalDimension.SquareGridCleaning
open Subdivision
open scoped BigOperators Classical

/-- Horizontal prefix, using the same strict odd-coordinate convention. -/
noncomputable def columnPrefix {L : ℕ} (w : Grid L → F2)
    (v : Fin (L+1)) (t : ℕ) : F2 := rowPrefix (fun q => w (q.2,q.1)) v t

lemma correction_horizontal_prefix {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (v : Fin (L+1))
    (hv : 0 < (v : ℕ)) (hvL : (v : ℕ)<L) (hve : (v : ℕ)%2=0)
    (t : ℕ) (htL : t<L) (hte : t%2=0) :
    correction w (⟨t,by omega⟩,v) = columnPrefix w v t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht0 : t=0
    · subst t
      simp [correction, StrictInterior, columnPrefix, prefix_zero]
    have ht2 : 2 ≤ t := by omega
    have hp := ih (t-2) (by omega) (by omega) (by omega)
    have hr := horizontal_recurrence hL w hw (t-1) v
      (by omega) (by omega) hv hvL (by omega) hve
    have he1 : t-1-1=t-2 := by omega
    have he2 : t-1+1=t := by omega
    simp only [he1,he2] at hr
    have hs := prefix_step (fun q : Grid L => w (q.2,q.1)) v (t-2)
      (by omega) (by omega)
    have he3 : t-2+2=t := by omega
    have he4 : t-2+1=t-1 := by omega
    simp only [he3,he4] at hs
    change columnPrefix w v t = columnPrefix w v (t-2) +
      w (⟨t-1,by omega⟩,v) at hs
    rw [hs,hr,← hp]
    change correction w (⟨t,by omega⟩,v) =
      correction w (⟨t-2,by omega⟩,v) +
        (correction w (⟨t-2,by omega⟩,v) + correction w (⟨t,by omega⟩,v))
    rw [← add_assoc,twice,zero_add]

lemma delta_top {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (u : Fin (L+1)) (hu : (u : ℕ)%2=0) :
    delta (correction w) (u,⟨L,by omega⟩) =
      correction w (u,⟨L-1,by omega⟩) := by
  classical
  unfold delta
  rw [Finset.sum_eq_single (u,⟨L-1,by omega⟩)]
  · simp [gridAdj,near,show L-1+1=L by omega]
  · intro p _ hp
    by_cases ha : gridAdj p (u,⟨L,by omega⟩)
    · simp only [ha,↓reduceIte]
      unfold correction
      split_ifs with hc
      · have hx := (gridLevel_zero_iff _ _).mp hc.2
        have hb := p.2.isLt
        have hn := p.1.isLt
        have hn' := u.isLt
        simp only [gridAdj,near,Fin.ext_iff] at ha
        have he : p = (u,⟨L-1,by omega⟩) := by
          apply Prod.ext
          · apply Fin.ext; change (p.1 : ℕ) = (u : ℕ); omega
          · apply Fin.ext; change (p.2 : ℕ) = L-1; omega
        exact False.elim (hp he)
      · rfl
    · simp [ha]
  · simp

lemma delta_right {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (v : Fin (L+1)) (hv : (v : ℕ)%2=0) :
    delta (correction w) (⟨L,by omega⟩,v) =
      correction w (⟨L-1,by omega⟩,v) := by
  classical
  unfold delta
  rw [Finset.sum_eq_single (⟨L-1,by omega⟩,v)]
  · simp [gridAdj,near,show L-1+1=L by omega]
  · intro p _ hp
    by_cases ha : gridAdj p (⟨L,by omega⟩,v)
    · simp only [ha,↓reduceIte]
      unfold correction
      split_ifs with hc
      · have hx := (gridLevel_zero_iff _ _).mp hc.2
        have hb := p.2.isLt
        have hn := p.1.isLt
        have hn' := v.isLt
        simp only [gridAdj,near,Fin.ext_iff] at ha
        have he : p = (⟨L-1,by omega⟩,v) := by
          apply Prod.ext
          · apply Fin.ext; change (p.1 : ℕ) = L-1; omega
          · apply Fin.ext; change (p.2 : ℕ) = (v : ℕ); omega
        exact False.elim (hp he)
      · rfl
    · simp [ha]
  · simp

/-- Exact top trace, before adding the original top boundary entry. -/
theorem top_trace {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (u : Fin (L+1)) (hu : (u : ℕ)%2=0) :
    delta (correction w) (u,⟨L,by omega⟩) = rowPrefix w u (L-1) := by
  rw [delta_top hL w u hu]
  exact correction_even w hw u ⟨L-1,by omega⟩ (by have := u.isLt; omega)
    (by change L-1<L; omega) hu (by change (L-1)%2=0; omega)

/-- Exact right trace, obtained by telescoping the horizontal recurrence. -/
theorem right_trace {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (v : Fin (L+1)) (hv : (v : ℕ)%2=0) :
    delta (correction w) (⟨L,by omega⟩,v) = columnPrefix w v (L-1) := by
  rw [delta_right hL w v hv]
  by_cases hv0 : (v : ℕ)=0
  · have ve : v = ⟨0,by omega⟩ := Fin.ext hv0
    rw [ve]
    unfold columnPrefix rowPrefix
    have hz (u : Fin (L+1)) : w (u,0)=0 := hw.2.1 _ (Or.inr rfl)
    simp [correction,StrictInterior,hz]
  · exact correction_horizontal_prefix hL w hw v (by omega)
      (by have := v.isLt; omega) hv (L-1) (by omega) (by omega)

end FractionalDimension.SquareGridCleaning
