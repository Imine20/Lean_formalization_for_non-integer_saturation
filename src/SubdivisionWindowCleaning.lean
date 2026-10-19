import SquareGridCleaningTrace

namespace FractionalDimension.SquareGridCleaning
open Subdivision
open scoped BigOperators Classical

/-- Each vertical/horizontal datum is sent to its own Z endpoint. -/
def boundaryProjection {L : ℕ} (p : Grid L) : Grid L :=
  if (p.1 : ℕ)%2=0 then (p.1,⟨L,by omega⟩) else (⟨L,by omega⟩,p.2)

lemma projection_top_iff {L : ℕ} (hL : L%2=1) (p : Grid L)
    (u : Fin (L+1)) (hu : (u : ℕ)%2=0) :
    boundaryProjection p = (u,⟨L,by omega⟩) ↔ p.1=u := by
  unfold boundaryProjection
  split_ifs with hp
  · simp
  · simp only [Prod.ext_iff,Fin.ext_iff]
    have := p.1.isLt
    have := u.isLt
    omega

lemma projection_right_iff {L : ℕ} (hL : L%2=1) (p : Grid L)
    (v : Fin (L+1)) :
    boundaryProjection p = (⟨L,by omega⟩,v) ↔ (p.1 : ℕ)%2=1 ∧ p.2=v := by
  by_cases hp : (p.1 : ℕ)%2=0
  · have hn : p.1 ≠ (⟨L,by omega⟩ : Fin (L+1)) := by
      intro he
      have hh := congrArg Fin.val he
      change (p.1 : ℕ)=L at hh
      omega
    simp [boundaryProjection,hp,hn]
  · simp [boundaryProjection,show (p.1 : ℕ)%2=1 by omega]

lemma full_vertical_trace {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (u : Fin (L+1)) (hu : (u : ℕ)%2=0) :
    (∑ v : Fin (L+1), w (u,v)) = rowPrefix w u (L-1) + w (u,⟨L,by omega⟩) := by
  classical
  have he (v : Fin (L+1)) : w (u,v) =
      (if (v : ℕ)%2=1 ∧ (v : ℕ)<L-1 then w (u,v) else 0) +
      (if v=⟨L,by omega⟩ then w (u,v) else 0) := by
    by_cases hv : v=⟨L,by omega⟩
    · subst v
      simp
    · have hb := v.isLt
      have hn : (v : ℕ) ≠ L := by intro h; exact hv (Fin.ext h)
      by_cases ho : (v : ℕ)%2=1
      · simp [hv,ho,show (v : ℕ)<L-1 by omega]
      · have hz := hw.1 (u,v) (by simp [gridLevel,hu,show (v : ℕ)%2=0 by omega])
        simp [hz]
  calc
    _ = ∑ v : Fin (L+1),
        ((if (v : ℕ)%2=1 ∧ (v : ℕ)<L-1 then w (u,v) else 0) +
         (if v=⟨L,by omega⟩ then w (u,v) else 0)) :=
      Finset.sum_congr rfl (fun v _ => he v)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [rowPrefix]

lemma full_horizontal_trace {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (v : Fin (L+1)) (hv : (v : ℕ)%2=0) :
    (∑ u : Fin (L+1), w (u,v)) = columnPrefix w v (L-1) + w (⟨L,by omega⟩,v) := by
  classical
  have he (u : Fin (L+1)) : w (u,v) =
      (if (u : ℕ)%2=1 ∧ (u : ℕ)<L-1 then w (u,v) else 0) +
      (if u=⟨L,by omega⟩ then w (u,v) else 0) := by
    by_cases hu : u=⟨L,by omega⟩
    · subst u
      simp
    · have hb := u.isLt
      have hn : (u : ℕ) ≠ L := by intro h; exact hu (Fin.ext h)
      by_cases ho : (u : ℕ)%2=1
      · simp [hu,ho,show (u : ℕ)<L-1 by omega]
      · have hz := hw.1 (u,v) (by simp [gridLevel,hv,show (u : ℕ)%2=0 by omega])
        simp [hz]
  calc
    _ = ∑ u : Fin (L+1),
        ((if (u : ℕ)%2=1 ∧ (u : ℕ)<L-1 then w (u,v) else 0) +
         (if u=⟨L,by omega⟩ then w (u,v) else 0)) :=
      Finset.sum_congr rfl (fun u _ => he u)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [columnPrefix,rowPrefix]

lemma projection_sum_top {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (u : Fin (L+1)) (hu : (u : ℕ)%2=0) :
    (∑ p : Grid L, if boundaryProjection p=(u,⟨L,by omega⟩) then w p else 0) =
      ∑ v : Fin (L+1), w (u,v) := by
  classical
  simp_rw [projection_top_iff hL _ u hu]
  rw [Fintype.sum_prod_type]
  have he (a : Fin (L+1)) :
      (∑ b : Fin (L+1), if a=u then w (a,b) else 0) =
        if a=u then ∑ b : Fin (L+1), w (a,b) else 0 := by
    by_cases h : a=u <;> simp [h]
  simp_rw [he]
  simp

lemma projection_sum_right {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (v : Fin (L+1)) (hv : (v : ℕ)%2=0) :
    (∑ p : Grid L, if boundaryProjection p=(⟨L,by omega⟩,v) then w p else 0) =
      ∑ u : Fin (L+1), w (u,v) := by
  classical
  simp_rw [projection_right_iff hL _ v]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : (u : ℕ)%2=1
  · simp [hu]
  · have hz := hw.1 (u,v) (by simp [gridLevel,hv,show (u : ℕ)%2=0 by omega])
    simp [hu,hz]

/-- Exact pushforward formula on the entire grid, with the original Admissible scope. -/
theorem cleaned_eq_boundary_pushforward {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L) :
    w q + delta (correction w) q =
      ∑ p : Grid L, if boundaryProjection p=q then w p else 0 := by
  classical
  by_cases hq : gridLevel q.1 q.2=1 ∧ ((q.1 : ℕ)=L ∨ (q.2 : ℕ)=L)
  · by_cases hu : (q.1 : ℕ)%2=0
    · have hv : q.2=⟨L,by omega⟩ := by
        apply Fin.ext
        rcases hq.2 with h | h
        · omega
        · exact h
      rcases q with ⟨u,v⟩
      change v=⟨L,by omega⟩ at hv
      rw [hv]
      rw [top_trace hL w hw u hu,projection_sum_top hL w u hu,
        full_vertical_trace hL w hw u hu,add_comm]
    · have hv : (q.2 : ℕ)%2=0 := by
        have hd := hq.1
        unfold gridLevel at hd
        split_ifs at hd <;> omega
      have he : q.1=⟨L,by omega⟩ := by
        apply Fin.ext
        rcases hq.2 with h | h
        · exact h
        · omega
      rcases q with ⟨u,v⟩
      change u=⟨L,by omega⟩ at he
      rw [he]
      rw [right_trace hL w hw v hv,projection_sum_right hL w hw v hv,
        full_horizontal_trace hL w hw v hv,add_comm]
  · rw [relative_cleaning hL w hw q hq]
    symm
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : boundaryProjection p=q
    · simp only [hp,↓reduceIte]
      apply hw.1
      intro hd
      apply hq
      rw [← hp]
      unfold boundaryProjection
      split_ifs with he
      · exact ⟨by simp [gridLevel,he,show L%2≠0 by omega],Or.inr rfl⟩
      · have hv : (p.2 : ℕ)%2=0 := by
          unfold gridLevel at hd
          split_ifs at hd <;> omega
        exact ⟨by simp [gridLevel,hv,show L%2≠0 by omega],Or.inl rfl⟩
    · simp [hp]

lemma projection_fiber_card {L : ℕ} (p : Grid L) :
    (Finset.univ.filter (fun q => boundaryProjection p=q)).card ≤ 1 := by
  classical
  have he : Finset.univ.filter (fun q => boundaryProjection p=q) = {boundaryProjection p} := by
    ext q
    simp [eq_comm]
  rw [he,Finset.card_singleton]

/-- Uniform single-face cleaning: independent of L, with both X sides and endpoints
included in the unchanged original Admissible hypothesis. -/
theorem weight_cleaned_le_uniform {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) :
    weight (fun q => w q + delta (correction w) q) ≤ weight w := by
  classical
  have he := funext (cleaned_eq_boundary_pushforward hL w hw)
  rw [he]
  simpa using weight_incidence_le (fun p q : Grid L => boundaryProjection p=q)
    w 1 projection_fiber_card

/-- Restriction to the strict face interior, without boundary entries. -/
noncomputable def interiorWord {L : ℕ} (w : Grid L → F2) (q : Grid L) : F2 :=
  if StrictInterior q then w q else 0

lemma interiorWord_admissible {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) : Admissible (interiorWord w) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro q hq
    simp [interiorWord,hw.1 q hq]
  · intro q hq
    have hn : ¬ StrictInterior q := by unfold StrictInterior; omega
    simp [interiorWord,hn]
  · intro r hr hz
    calc
      _ = ∑ q : Grid L, if gridAdj r q then w q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases ha : gridAdj r q
        · simp only [ha,↓reduceIte]
          by_cases hi : StrictInterior q
          · simp [interiorWord,hi]
          · have hx := (gridLevel_two_iff _ _).mp hz
            have hb := q.1.isLt
            have hb' := q.2.isLt
            have hside : (q.1 : ℕ)=0 ∨ (q.2 : ℕ)=0 := by
              simp only [gridAdj,near,Fin.ext_iff] at ha
              unfold StrictInterior at hr hi
              omega
            simp [interiorWord,hi,hw.2.1 q hside]
        · simp [ha]
      _ = 0 := hw.2.2 r hr hz

lemma correction_interiorWord {L : ℕ} (w : Grid L → F2) :
    correction (interiorWord w) = correction w := by
  classical
  funext p
  unfold correction
  split_ifs with hp
  · apply Finset.sum_congr rfl
    intro q _
    split_ifs with hq
    · have he := congrArg Fin.val hq.1
      have hi : StrictInterior q := by
        rcases hp.1 with ⟨hp0,hpL,hp1,hpL1⟩
        unfold StrictInterior
        change (q.1 : ℕ)=(p.1 : ℕ) at he
        have hq2 := q.2.isLt
        exact ⟨by omega,by omega,by omega,by omega⟩
      simp [interiorWord,hi]
    · rfl
  · rfl

/-- Only the change on the two Z sides, excluding the original boundary word. -/
noncomputable def boundaryChange {L : ℕ} (w : Grid L → F2) (q : Grid L) : F2 :=
  if gridLevel q.1 q.2=1 ∧ ((q.1 : ℕ)=L ∨ (q.2 : ℕ)=L) then
    delta (correction w) q else 0

lemma boundaryChange_eq_cleaned_interior {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) :
    boundaryChange w = fun q => interiorWord w q + delta (correction (interiorWord w)) q := by
  classical
  funext q
  by_cases hq : gridLevel q.1 q.2=1 ∧ ((q.1 : ℕ)=L ∨ (q.2 : ℕ)=L)
  · have hn : ¬ StrictInterior q := by unfold StrictInterior; omega
    simp [boundaryChange,hq,interiorWord,hn,correction_interiorWord]
  · rw [relative_cleaning hL (interiorWord w) (interiorWord_admissible hL w hw) q hq]
    simp [boundaryChange,hq]

/-- Exact boundary transfer, with all sources restricted to the strict interior. -/
theorem boundaryChange_eq_pushforward_interior {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L) :
    boundaryChange w q = ∑ p : Grid L,
      if boundaryProjection p=q then interiorWord w p else 0 := by
  rw [boundaryChange_eq_cleaned_interior hL w hw]
  exact cleaned_eq_boundary_pushforward hL (interiorWord w)
    (interiorWord_admissible hL w hw) q

/-- Each changed nonzero boundary value has a nonzero source in its own
vertical/horizontal strict interior fiber. -/
theorem boundaryChange_has_source {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L)
    (hq : boundaryChange w q ≠ 0) :
    ∃ p : Grid L, StrictInterior p ∧ w p ≠ 0 ∧ boundaryProjection p=q := by
  classical
  rw [boundaryChange_eq_pushforward_interior hL w hw q] at hq
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  by_cases he : boundaryProjection p=q
  · simp only [he,↓reduceIte] at hp
    have hi : StrictInterior p := by
      by_contra hn
      simp [interiorWord,hn] at hp
    exact ⟨p,hi,by simpa [interiorWord,hi] using hp,he⟩
  · simp [he] at hp

/-- Explicit boundary-transfer count: each newly changed Z-side datum is paid
for by a strict interior datum in its disjoint vertical/horizontal fiber. -/
theorem weight_boundaryChange_le_interior {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) :
    weight (boundaryChange w) ≤ weight (interiorWord w) := by
  rw [boundaryChange_eq_cleaned_interior hL w hw]
  exact weight_cleaned_le_uniform hL (interiorWord w) (interiorWord_admissible hL w hw)

end FractionalDimension.SquareGridCleaning
