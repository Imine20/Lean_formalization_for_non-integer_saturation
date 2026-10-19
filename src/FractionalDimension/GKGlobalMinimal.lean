import FractionalDimension.GKGlobalCoset
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Exact replacement of one genuine shared corner, leaving the other family
unchanged. -/
noncomputable def GlobalData.replace00 (d : GlobalData G I J) (h : G)
    (c r : I → J → F2) : GlobalData G I J :=
  { d with c00 := Function.update d.c00 h c, r00 := Function.update d.r00 h r }

noncomputable def GlobalData.replace11 (d : GlobalData G I J) (h : G)
    (c r : I → J → F2) : GlobalData G I J :=
  { d with c11 := Function.update d.c11 h c, r11 := Function.update d.r11 h r }

/-- A local update changes total line norm by precisely its local change. -/
theorem global_line_update_sum (c0 r0 : G → I → J → F2) (h : G)
    (c r : I → J → F2) :
    (∑ g, (nonzeroCols (Function.update c0 h c g) + nonzeroRows (Function.update r0 h r g))) +
      (nonzeroCols (c0 h) + nonzeroRows (r0 h)) =
    (∑ g, (nonzeroCols (c0 g) + nonzeroRows (r0 g))) + (nonzeroCols c + nonzeroRows r) := by
  classical
  have he : (fun g => nonzeroCols (Function.update c0 h c g) +
      nonzeroRows (Function.update r0 h r g)) =
      Function.update (fun g => nonzeroCols (c0 g) + nonzeroRows (r0 g)) h
        (nonzeroCols c + nonzeroRows r) := by
    funext g
    by_cases hg : g = h <;> simp [hg, Function.update]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ h)]
  have hs := Finset.sum_erase_add Finset.univ (fun g => nonzeroCols (c0 g) + nonzeroRows (r0 g)) (Finset.mem_univ h)
  dsimp at hs
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

theorem global_replace00_norm (d : GlobalData G I J) (h : G) (c r : I → J → F2) :
    (d.replace00 h c r).norm + (nonzeroCols (d.c00 h) + nonzeroRows (d.r00 h)) =
    d.norm + (nonzeroCols c + nonzeroRows r) := by
  have he := global_line_update_sum d.c00 d.r00 h c r
  simp only [GlobalData.norm, GlobalData.replace00]
  omega

theorem global_replace11_norm (d : GlobalData G I J) (h : G) (c r : I → J → F2) :
    (d.replace11 h c r).norm + (nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h)) =
    d.norm + (nonzeroCols c + nonzeroRows r) := by
  have he := global_line_update_sum d.c11 d.r11 h c r
  simp only [GlobalData.norm, GlobalData.replace11]
  omega

/-- Two equal binary sums have equal column and row transfers. -/
theorem global_binary_transfer (c r c' r' : I → J → F2) (he : c + r = c' + r') :
    c' - c = r' - r := by
  have ht : c' - c = r - r' := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa [add_comm] using he.symm
  rw [ht]
  ext i j
  simp only [Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-- The physical word changes by the actual patch at 00, not by an abstract
coset relation. -/
theorem global_replace00_word (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (d : GlobalData G I J) (h : G) (c r : I → J → F2) :
    (d.replace00 h c r).word a b invI invJ - d.word a b invI invJ =
      liftX a b invI invJ false h (r - d.r00 h) := by
  ext f
  by_cases hh : f.1 = h
  · subst h
    simp [GlobalData.replace00, GlobalData.word, flatten00, liftX, Function.update]
  · simp [GlobalData.replace00, GlobalData.word, flatten00, liftX, Function.update, hh, Ne.symm hh]

/-- Any alternative local decomposition is a compatible global move. -/
theorem global_replace00_compatible (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB)
    (h : G) (c r : I → J → F2) (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (he : d.c00 h + d.r00 h = c + r) :
    (d.replace00 h c r).Compatible a b invI invJ CA CB := by
  constructor
  · intro g
    by_cases hg : g = h
    · subst g; simpa [GlobalData.replace00] using ⟨hc,hr,(hd.1 h).2.2⟩
    · simpa [GlobalData.replace00, Function.update, hg] using hd.1 g
  · ext f
    have hh := congrFun hd.2 f
    change flatten11 a b invI invJ d.c11 f + Function.update d.r00 h r f.1 f.2.1 f.2.2 =
      Function.update d.c00 h c f.1 f.2.1 f.2.2 + flatten11 a b invI invJ d.r11 f
    change flatten11 a b invI invJ d.c11 f + d.r00 f.1 f.2.1 f.2.2 =
      d.c00 f.1 f.2.1 f.2.2 + flatten11 a b invI invJ d.r11 f at hh
    by_cases hf : f.1 = h
    · subst h
      simp only [Function.update_self]
      have ht := congrFun (congrFun (global_binary_transfer _ _ _ _ he) f.2.1) f.2.2
      simp only [Pi.sub_apply] at ht
      linear_combination hh - ht
    · simpa [Function.update, hf] using hh

/-- Both updates remain in the *actual* supplied-row stabilizer coset. -/
theorem global_replace00_inCoset
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r0 : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r0 ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (w : Face G I J → F2) (d : GlobalData G I J)
    (hd : d.InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w)
    (h : G) (c r : I → J → F2) (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (he : d.c00 h + d.r00 h = c + r) :
    (d.replace00 h c r).InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w := by
  refine ⟨global_replace00_compatible a b invI invJ CA CB d hd.1 h c r hc hr he,?_⟩
  obtain ⟨t,ht,hct,hrt,hpall,hp⟩ := global_decomposition_transfer_spanning
    a b invI invJ u v r0 z hA hB CA CB hu hv false h (d.c00 h) (d.r00 h) c r
    (hd.1.1 h).1 (hd.1.1 h).2.1 hc hr he
  have htr : r - d.r00 h = t := by
    rw [hrt]
    calc
      _ = -t := by abel
      _ = t := by ext i j; exact CharTwo.neg_eq _
  rw [← htr] at hp
  have heq : (faceVector ((d.replace00 h c r).word a b invI invJ - w),0) =
      patchXLinear a b invI invJ false h (r - d.r00 h) +
      (faceVector (d.word a b invI invJ - w),0) := by
    have ht := global_replace00_word a b invI invJ d h c r
    apply Prod.ext
    · funext q
      change ((d.replace00 h c r).word a b invI invJ - w) _ =
        liftX a b invI invJ false h (r - d.r00 h) _ + (d.word a b invI invJ - w) _
      rw [← ht]
      simp only [Pi.sub_apply]; abel
    · rfl
  rw [heq]
  exact Submodule.add_mem _ hp hd.2

/-- The 00 half of LZ Lemma 7: every joint coset minimum is locally minimal
for the cross-sum at every 00 corner. -/
theorem global_coset_minimal00
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r0 : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r0 ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (w : Face G I J → F2) (d : GlobalData G I J)
    (hd : d.InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w)
    (hm : ∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB
      (code a b invI invJ u v r0 z hA hB) w → d.norm ≤ e.norm) (h : G) :
    MinimalDecomposition CA CB (d.c00 h + d.r00 h) (d.c00 h) (d.r00 h) := by
  refine ⟨(hd.1.1 h).1,(hd.1.1 h).2.1,rfl,?_⟩
  intro c hc r hr he
  have hp := global_replace00_inCoset a b invI invJ u v r0 z hA hB CA CB hu hv w d hd h c r hc hr he
  have hn := hm _ hp
  have he := global_replace00_norm d h c r
  omega
/-- Exact physical patch for replacement at the 11 corner. -/
theorem global_replace11_word (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (d : GlobalData G I J) (h : G) (c r : I → J → F2) :
    (d.replace11 h c r).word a b invI invJ - d.word a b invI invJ =
      liftX a b invI invJ true h (c - d.c11 h) := by
  ext f
  by_cases hh : a f.2.1 * f.1 * b f.2.2 = h
  · subst h
    simp [GlobalData.replace11, GlobalData.word, flatten11, liftX, Function.update]
  · simp [GlobalData.replace11, GlobalData.word, flatten11, liftX, Function.update, hh, Ne.symm hh]

theorem global_replace11_compatible (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB)
    (h : G) (c r : I → J → F2) (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (he : d.c11 h + d.r11 h = c + r) :
    (d.replace11 h c r).Compatible a b invI invJ CA CB := by
  constructor
  · intro g
    by_cases hg : g = h
    · subst g; simpa [GlobalData.replace11] using ⟨(hd.1 h).1,(hd.1 h).2.1,hc,hr⟩
    · simpa [GlobalData.replace11, Function.update, hg] using hd.1 g
  · ext f
    have hh := congrFun hd.2 f
    change Function.update d.c11 h c (a f.2.1 * f.1 * b f.2.2) (invI f.2.1) (invJ f.2.2) +
      flatten00 d.r00 f = flatten00 d.c00 f +
      Function.update d.r11 h r (a f.2.1 * f.1 * b f.2.2) (invI f.2.1) (invJ f.2.2)
    change d.c11 (a f.2.1 * f.1 * b f.2.2) (invI f.2.1) (invJ f.2.2) +
      flatten00 d.r00 f = flatten00 d.c00 f +
      d.r11 (a f.2.1 * f.1 * b f.2.2) (invI f.2.1) (invJ f.2.2) at hh
    by_cases hf : a f.2.1 * f.1 * b f.2.2 = h
    · subst h
      simp only [Function.update_self]
      have ht := congrFun (congrFun (global_binary_transfer _ _ _ _ he) (invI f.2.1)) (invJ f.2.2)
      simp only [Pi.sub_apply] at ht
      linear_combination hh + ht
    · simpa [Function.update, hf] using hh

theorem global_replace11_inCoset
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r0 : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r0 ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (w : Face G I J → F2) (d : GlobalData G I J)
    (hd : d.InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w)
    (h : G) (c r : I → J → F2) (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (he : d.c11 h + d.r11 h = c + r) :
    (d.replace11 h c r).InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w := by
  refine ⟨global_replace11_compatible a b invI invJ CA CB d hd.1 h c r hc hr he,?_⟩
  obtain ⟨t,ht,hct,hrt,hpall,hp⟩ := global_decomposition_transfer_spanning
    a b invI invJ u v r0 z hA hB CA CB hu hv true h (d.c11 h) (d.r11 h) c r
    (hd.1.1 h).2.2.1 (hd.1.1 h).2.2.2 hc hr he
  have htc : c - d.c11 h = t := by rw [hct]; abel
  rw [← htc] at hp
  have heq : (faceVector ((d.replace11 h c r).word a b invI invJ - w),0) =
      patchXLinear a b invI invJ true h (c - d.c11 h) +
      (faceVector (d.word a b invI invJ - w),0) := by
    have ht := global_replace11_word a b invI invJ d h c r
    apply Prod.ext
    · funext q
      change ((d.replace11 h c r).word a b invI invJ - w) _ =
        liftX a b invI invJ true h (c - d.c11 h) _ + (d.word a b invI invJ - w) _
      rw [← ht]
      simp only [Pi.sub_apply]; abel
    · rfl
  rw [heq]
  exact Submodule.add_mem _ hp hd.2

theorem global_coset_minimal11
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r0 : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r0 ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (w : Face G I J → F2) (d : GlobalData G I J)
    (hd : d.InCoset a b invI invJ CA CB (code a b invI invJ u v r0 z hA hB) w)
    (hm : ∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB
      (code a b invI invJ u v r0 z hA hB) w → d.norm ≤ e.norm) (h : G) :
    MinimalDecomposition CA CB (d.c11 h + d.r11 h) (d.c11 h) (d.r11 h) := by
  refine ⟨(hd.1.1 h).2.2.1,(hd.1.1 h).2.2.2,rfl,?_⟩
  intro c hc r hr he
  have hp := global_replace11_inCoset a b invI invJ u v r0 z hA hB CA CB hu hv w d hd h c r hc hr he
  have hn := hm _ hp
  have he := global_replace11_norm d h c r
  omega
end
end FractionalDimension.GKDistance
