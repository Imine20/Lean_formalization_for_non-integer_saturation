import FractionalDimension.SubdivisionNormalForms

namespace FractionalDimension.SquareGridCleaning
open Subdivision
open scoped BigOperators

noncomputable def rowPrefix {L : ℕ} (w : Grid L → F2) (u : Fin (L+1)) (t : ℕ) : F2 :=
  ∑ v : Fin (L+1), if (v : ℕ) % 2 = 1 ∧ (v : ℕ) < t then w (u,v) else 0

/-- The specified finite-rowPrefix correction, supported on strict interior X checks. -/
noncomputable def correction {L : ℕ} (w : Grid L → F2) (p : Grid L) : F2 := by
  classical
  exact if StrictInterior p ∧ gridLevel p.1 p.2 = 0 then
    ∑ q : Grid L, if q.1 = p.1 ∧ (q.2 : ℕ) % 2 = 1 ∧ (q.2 : ℕ) < p.2 then w q else 0
  else 0

noncomputable def delta {L : ℕ} (c : Grid L → F2) (q : Grid L) : F2 :=
  ∑ p : Grid L, if gridAdj p q then c p else 0

/-- The hypotheses include both X sides, including their endpoints. -/
def Admissible {L : ℕ} (w : Grid L → F2) : Prop :=
  (∀ q, gridLevel q.1 q.2 ≠ 1 → w q = 0) ∧
  (∀ q, (q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0 → w q = 0) ∧
  (∀ r, StrictInterior r → gridLevel r.1 r.2 = 2 →
    (∑ q : Grid L, if gridAdj r q then w q else 0) = 0)

lemma twice (x : F2) : x+x=0 := by
  have h : (2 : F2) = 0 := by decide
  calc x+x = 2*x := by ring
       _ = 0 := by rw [h, zero_mul]

lemma prefix_zero {L : ℕ} (w : Grid L → F2) (u) : rowPrefix w u 0 = 0 := by
  simp [rowPrefix]

lemma prefix_step {L : ℕ} (w : Grid L → F2) (u : Fin (L+1))
    (t : ℕ) (ht : t % 2 = 0) (hb : t+1 < L+1) :
    rowPrefix w u (t+2) = rowPrefix w u t + w (u, ⟨t+1,hb⟩) := by
  classical
  let b : Fin (L+1) := ⟨t+1,hb⟩
  have hpoint (v : Fin (L+1)) :
      (if (v : ℕ)%2=1 ∧ (v : ℕ)<t+2 then w (u,v) else 0) =
      (if (v : ℕ)%2=1 ∧ (v : ℕ)<t then w (u,v) else 0) +
      (if v=b then w (u,v) else 0) := by
    have hv : v=b ↔ (v : ℕ)=t+1 := Fin.ext_iff
    by_cases he : v=b
    · have ve : (v : ℕ)=t+1 := hv.mp he
      simp [he, b, show (t+1)%2=1 by omega, show ¬t+1<t by omega]
    · have hn := mt hv.mpr he
      have hh : ((v : ℕ)%2=1 ∧ (v : ℕ)<t+2) ↔ ((v : ℕ)%2=1 ∧ (v : ℕ)<t) := by omega
      simp [hh,he]
  unfold rowPrefix
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp [b]

lemma correction_eq_prefix {L : ℕ} (w : Grid L → F2) (p : Grid L)
    (hp : StrictInterior p) (hx : gridLevel p.1 p.2 = 0) :
    correction w p = rowPrefix w p.1 p.2 := by
  classical
  simp only [correction, hp, hx, and_self, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  have hi (x : Fin (L+1)) :
      (∑ v : Fin (L+1), if x = p.1 ∧ (v : ℕ)%2=1 ∧ (v : ℕ)<p.2 then w (x,v) else 0) =
      if x = p.1 then rowPrefix w p.1 p.2 else 0 := by
    by_cases h : x=p.1
    · subst x; simp [rowPrefix]
    · simp [h]
  simp_rw [hi]
  simp

/-- At an interior point the actual grid adjacency sum has precisely four terms. -/
lemma sum_neighbors {L : ℕ} (f : Grid L → F2) (u v : ℕ)
    (hu : 0<u) (huL : u<L) (hv : 0<v) (hvL : v<L) :
    (∑ q : Grid L, if gridAdj (⟨u,by omega⟩,⟨v,by omega⟩) q then f q else 0) =
      f (⟨u-1,by omega⟩,⟨v,by omega⟩) +
      f (⟨u+1,by omega⟩,⟨v,by omega⟩) +
      f (⟨u,by omega⟩,⟨v-1,by omega⟩) +
      f (⟨u,by omega⟩,⟨v+1,by omega⟩) := by
  classical
  let a : Grid L := (⟨u-1,by omega⟩,⟨v,by omega⟩)
  let b : Grid L := (⟨u+1,by omega⟩,⟨v,by omega⟩)
  let c : Grid L := (⟨u,by omega⟩,⟨v-1,by omega⟩)
  let d : Grid L := (⟨u,by omega⟩,⟨v+1,by omega⟩)
  have hs : Finset.univ.filter (fun q : Grid L => gridAdj (⟨u,by omega⟩,⟨v,by omega⟩) q) = {a,b,c,d} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, gridAdj, near, Prod.ext_iff, Fin.ext_iff, a,b,c,d]
    omega
  have hab : a ≠ b := by simp only [a,b, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  have hac : a ≠ c := by simp only [a,c, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  have had : a ≠ d := by simp only [a,d, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  have hbc : b ≠ c := by simp only [b,c, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  have hbd : b ≠ d := by simp only [b,d, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  have hcd : c ≠ d := by simp only [c,d, ne_eq, Prod.ext_iff, Fin.ext_iff]; omega
  rw [← Finset.sum_filter, hs]
  simp [hab,hac,had,hbc,hbd,hcd,add_assoc,a,b,c,d]

lemma prefix_left_zero {L : ℕ} (w : Grid L → F2) (hw : Admissible w)
    (u : Fin (L+1)) (hu : (u : ℕ)=0) (t : ℕ) : rowPrefix w u t = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  split_ifs
  · exact hw.2.1 (u,v) (Or.inl hu)
  · rfl

/-- Even coordinates on the two near sides have zero prefix, so the same
formula holds at those endpoints as at strict interior X checks. -/
lemma correction_even {L : ℕ} (w : Grid L → F2) (hw : Admissible w)
    (u v : Fin (L+1)) (hu : (u : ℕ)<L) (hv : (v : ℕ)<L)
    (heu : (u : ℕ)%2=0) (hev : (v : ℕ)%2=0) :
    correction w (u,v) = rowPrefix w u v := by
  by_cases hu0 : (u : ℕ)=0
  · rw [prefix_left_zero w hw u hu0]
    simp [correction, StrictInterior, hu0]
  by_cases hv0 : (v : ℕ)=0
  · simp [correction, StrictInterior, hv0, rowPrefix]
  apply correction_eq_prefix
  · exact ⟨Nat.pos_of_ne_zero hu0, hu, Nat.pos_of_ne_zero hv0, hv⟩
  · simp [gridLevel,heu,hev]

lemma gridAdj_symm {L : ℕ} (p q : Grid L) : gridAdj p q ↔ gridAdj q p := by
  simp only [gridAdj,near,Fin.ext_iff]
  omega

lemma delta_interior {L : ℕ} (c : Grid L → F2) (u v : ℕ)
    (hu : 0<u) (huL : u<L) (hv : 0<v) (hvL : v<L) :
    delta c (⟨u,by omega⟩,⟨v,by omega⟩) =
      c (⟨u-1,by omega⟩,⟨v,by omega⟩) +
      c (⟨u+1,by omega⟩,⟨v,by omega⟩) +
      c (⟨u,by omega⟩,⟨v-1,by omega⟩) +
      c (⟨u,by omega⟩,⟨v+1,by omega⟩) := by
  unfold delta
  rw [← sum_neighbors c u v hu huL hv hvL]
  apply Finset.sum_congr rfl
  intro p _
  exact if_congr (gridAdj_symm p _) rfl rfl

lemma correction_not_even {L : ℕ} (w : Grid L → F2) (p : Grid L)
    (h : gridLevel p.1 p.2 ≠ 0) : correction w p = 0 := by
  simp [correction,h]

/-- Horizontal integration of the actual oo syndrome, starting at v=0. -/
lemma horizontal_prefix {L : ℕ} (w : Grid L → F2) (hw : Admissible w)
    (u : ℕ) (hu : 0<u) (huL : u<L) (huo : u%2=1)
    (v : ℕ) (hv : v<L) (hve : v%2=0) :
    w (⟨u,by omega⟩,⟨v,by omega⟩) =
      rowPrefix w ⟨u-1,by omega⟩ v + rowPrefix w ⟨u+1,by omega⟩ v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hv0 : v=0
    · subst v
      rw [prefix_zero,prefix_zero,add_zero]
      exact hw.2.1 _ (Or.inr rfl)
    have hv2 : 2 ≤ v := by omega
    have ht : (v-2)%2=0 := by omega
    have hp := ih (v-2) (by omega) (by omega) ht
    have hz := hw.2.2 (⟨u,by omega⟩,⟨v-1,by omega⟩)
      (show StrictInterior ((⟨u,by omega⟩,⟨v-1,by omega⟩) : Grid L) from
        ⟨hu,huL,(show 0<v-1 by omega),(show v-1<L by omega)⟩)
      (show gridLevel u (v-1)=2 by simp [gridLevel, show u%2≠0 by omega, show (v-1)%2≠0 by omega])
    rw [sum_neighbors w u (v-1) hu huL (by omega) (by omega)] at hz
    have hs : v-1-1=v-2 := by omega
    have hs' : v-1+1=v := by omega
    simp only [hs,hs'] at hz
    have hl := prefix_step w (⟨u-1,by omega⟩ : Fin (L+1)) (v-2) ht (by omega)
    have hr := prefix_step w (⟨u+1,by omega⟩ : Fin (L+1)) (v-2) ht (by omega)
    have ht2 : v-2+2=v := by omega
    have ht1 : v-2+1=v-1 := by omega
    simp only [ht2,ht1] at hl hr
    rw [hl,hr]
    rw [hp] at hz
    -- All rearrangements are in the additive group of F₂.
    have he := congrArg (fun z : F2 => z + w (⟨u,by omega⟩,⟨v,by omega⟩)) hz
    simp only [add_assoc, twice, add_zero, zero_add] at he
    calc
      _ = (w (⟨u-1,by omega⟩,⟨v-1,by omega⟩) +
          w (⟨u+1,by omega⟩,⟨v-1,by omega⟩)) +
          (rowPrefix w ⟨u-1,by omega⟩ (v-2) + rowPrefix w ⟨u+1,by omega⟩ (v-2)) := by simpa only [add_assoc] using he.symm
      _ = _ := by abel

lemma correction_odd {L : ℕ} (w : Grid L → F2) (p : Grid L)
    (h : (p.1 : ℕ)%2=1 ∨ (p.2 : ℕ)%2=1) : correction w p = 0 := by
  apply correction_not_even
  intro he
  have hh := (gridLevel_zero_iff _ _).mp he
  omega

/-- The explicit correction cancels every strict interior data entry. -/
theorem delta_correction_interior {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L)
    (hq : StrictInterior q) (hd : gridLevel q.1 q.2=1) :
    delta (correction w) q = w q := by
  rcases q with ⟨⟨u,huB⟩,⟨v,hvB⟩⟩
  rcases hq with ⟨hu,huL,hv,hvL⟩
  change 0<u at hu; change u<L at huL
  change 0<v at hv; change v<L at hvL
  change gridLevel u v=1 at hd
  rw [delta_interior _ u v hu huL hv hvL]
  by_cases hue : u%2=0
  · have hvo : v%2=1 := by unfold gridLevel at hd; split_ifs at hd; omega
    rw [correction_odd w _ (Or.inr hvo), correction_odd w _ (Or.inr hvo)]
    rw [correction_even w hw _ _ huL (show v-1<L by omega) hue (show (v-1)%2=0 by omega),
      correction_even w hw _ _ huL (show v+1<L by omega) hue (show (v+1)%2=0 by omega)]
    simp only [zero_add]
    have hs := prefix_step w (⟨u,huB⟩ : Fin (L+1)) (v-1) (by omega) (by omega)
    have h1 : v-1+1=v := by omega
    have h2 : v-1+2=v+1 := by omega
    simp only [h1,h2] at hs
    rw [hs]
    calc
      _ = (rowPrefix w ⟨u,huB⟩ (v-1) + rowPrefix w ⟨u,huB⟩ (v-1)) + w (⟨u,huB⟩,⟨v,hvB⟩) := by abel
      _ = _ := by rw [twice,zero_add]
  · have huo : u%2=1 := by omega
    have hve : v%2=0 := by unfold gridLevel at hd; split_ifs at hd <;> omega
    rw [correction_odd w ((⟨u,huB⟩,⟨v-1,by omega⟩) : Grid L) (Or.inl huo),
      correction_odd w ((⟨u,huB⟩,⟨v+1,by omega⟩) : Grid L) (Or.inl huo)]
    rw [correction_even w hw _ _ (show u-1<L by omega) hvL (show (u-1)%2=0 by omega) hve,
      correction_even w hw _ _ (show u+1<L by omega) hvL (show (u+1)%2=0 by omega) hve]
    simp only [add_zero]
    exact (horizontal_prefix w hw u hu huL huo v hvL hve).symm

/-- No correction term can reach either X boundary. -/
theorem delta_correction_X_boundary {L : ℕ} (w : Grid L → F2) (q : Grid L)
    (hq : (q.1 : ℕ)=0 ∨ (q.2 : ℕ)=0) : delta (correction w) q = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  by_cases hpq : gridAdj p q
  · simp only [hpq, ↓reduceIte]
    unfold correction
    split_ifs with hp
    · have hh := interior_X_neighbor_positive p q hp.1 hp.2 hpq
      omega
    · rfl
  · simp [hpq]

/-- Non-data coordinates receive no correction at all. -/
theorem delta_correction_nondata {L : ℕ} (w : Grid L → F2) (q : Grid L)
    (hq : gridLevel q.1 q.2 ≠ 1) : delta (correction w) q = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  by_cases hpq : gridAdj p q
  · simp only [hpq, ↓reduceIte]
    unfold correction
    split_ifs with hp
    · exact False.elim (hq (gridAdj_zero_level_one p q hp.2 hpq))
    · rfl
  · simp [hpq]

/-- Single-face relative cleaning: the residual is supported only on mixed
parity data on the two Z sides. No syndrome is assumed on those sides. -/
theorem relative_cleaning {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L)
    (hq : ¬ (gridLevel q.1 q.2=1 ∧ ((q.1 : ℕ)=L ∨ (q.2 : ℕ)=L))) :
    w q + delta (correction w) q = 0 := by
  by_cases hd : gridLevel q.1 q.2=1
  · by_cases hx : (q.1 : ℕ)=0 ∨ (q.2 : ℕ)=0
    · rw [hw.2.1 q hx,delta_correction_X_boundary w q hx,add_zero]
    · have hq1 := q.1.isLt
      have hq2 := q.2.isLt
      have hi : StrictInterior q := by unfold StrictInterior; omega
      rw [delta_correction_interior hL w hw q hi hd,twice]
  · rw [hw.1 q hd,delta_correction_nondata w q hd,add_zero]

theorem strict_interior_cleaned {L : ℕ} (hL : L%2=1)
    (w : Grid L → F2) (hw : Admissible w) (q : Grid L) (hq : StrictInterior q) :
    w q + delta (correction w) q = 0 := by
  apply relative_cleaning hL w hw q
  rcases hq with ⟨_,hu,_,hv⟩
  omega

theorem X_boundary_cleaned {L : ℕ} (w : Grid L → F2) (hw : Admissible w)
    (q : Grid L) (hq : (q.1 : ℕ)=0 ∨ (q.2 : ℕ)=0) :
    w q + delta (correction w) q = 0 := by
  rw [hw.2.1 q hq,delta_correction_X_boundary w q hq,add_zero]

/-- The vertical recurrence at (2i,2j-1), including j=1 where the lower
coefficient lies on v=0 and is zero. -/
theorem vertical_recurrence {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (u v : ℕ) (hu : 0<u) (huL : u<L)
    (hv : 0<v) (hvL : v<L) (hue : u%2=0) (hvo : v%2=1) :
    w (⟨u,by omega⟩,⟨v,by omega⟩) =
      correction w (⟨u,by omega⟩,⟨v-1,by omega⟩) +
      correction w (⟨u,by omega⟩,⟨v+1,by omega⟩) := by
  have he := delta_correction_interior hL w hw
    ((⟨u,by omega⟩,⟨v,by omega⟩) : Grid L)
    ⟨hu,huL,hv,hvL⟩ (by simp [gridLevel,hue,show v%2≠0 by omega])
  rw [delta_interior _ u v hu huL hv hvL,
    correction_odd w _ (Or.inr hvo),correction_odd w _ (Or.inr hvo)] at he
  simpa only [zero_add] using he.symm

/-- The horizontal recurrence at (2i-1,2j), including i=1 where the left
coefficient lies on u=0 and is zero. -/
theorem horizontal_recurrence {L : ℕ} (hL : L%2=1) (w : Grid L → F2)
    (hw : Admissible w) (u v : ℕ) (hu : 0<u) (huL : u<L)
    (hv : 0<v) (hvL : v<L) (huo : u%2=1) (hve : v%2=0) :
    w (⟨u,by omega⟩,⟨v,by omega⟩) =
      correction w (⟨u-1,by omega⟩,⟨v,by omega⟩) +
      correction w (⟨u+1,by omega⟩,⟨v,by omega⟩) := by
  have he := delta_correction_interior hL w hw
    ((⟨u,by omega⟩,⟨v,by omega⟩) : Grid L)
    ⟨hu,huL,hv,hvL⟩ (by simp [gridLevel,show u%2≠0 by omega,hve])
  rw [delta_interior _ u v hu huL hv hvL,
    correction_odd w ((⟨u,by omega⟩,⟨v-1,by omega⟩) : Grid L) (Or.inl huo),
    correction_odd w ((⟨u,by omega⟩,⟨v+1,by omega⟩) : Grid L) (Or.inl huo)] at he
  simpa only [add_zero] using he.symm

/-- The smallest odd grid has no strict interior coefficient. -/
theorem correction_L_one (w : Grid 1 → F2) (p : Grid 1) : correction w p = 0 := by
  classical
  unfold correction
  split_ifs with hp
  · rcases hp.1 with ⟨hu,huL,_,_⟩
    omega
  · rfl

end FractionalDimension.SquareGridCleaning
