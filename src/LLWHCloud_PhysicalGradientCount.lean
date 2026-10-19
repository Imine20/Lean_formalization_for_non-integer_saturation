import LLWHCloud_PhysicalTraceBoundary

namespace FractionalDimension.Subdivision.PhysicalGradientCount
open Subdivision RectangleTrace SquareGridCleaning PhysicalTraceBoundary
open scoped BigOperators Classical
variable {X Q Z F : Type*}

/-- Read the original X owner from the actual canonical key. -/
def keyXOwner (C : TannerSquares X Q Z F) : VertexKey X Q Z F → Option X
  | .oldX x => some x
  | .xEdge x _ _ => some x
  | .interior f _ _ => some (C.x f)
  | _ => none

theorem face_owner (C : TannerSquares X Q Z F) (L : ℕ) (f : F) (p : Grid L)
    (hu : p.1.val < L) (hv : p.2.val < L) :
    keyXOwner C (siteKey C L (site C L (.face f p))) = some (C.x f) := by
  change keyXOwner C (faceKey C L f p.1 p.2) = _
  unfold faceKey
  split_ifs <;> first | rfl | omega

theorem mixed_owner_eq (C : TannerSquares X Q Z F) (m : ℕ)
    (f g : F) (e d : Edge m)
    (h : faceMixedSite C m f e = faceMixedSite C m g d) : C.x f = C.x g := by
  have hk := congrArg (fun v : QSite C (2*m+1) => keyXOwner C (siteKey C _ v.val)) h
  have hf := face_owner C (2*m+1) f (mixed e)
    (mixed_below_Zsides m e).1 (mixed_below_Zsides m e).2
  have hg := face_owner C (2*m+1) g (mixed d)
    (mixed_below_Zsides m d).1 (mixed_below_Zsides m d).2
  exact Option.some.inj (hf.symm.trans (hk.trans hg))

theorem mixed_injective (m : ℕ) : Function.Injective (@mixed m) := by
  intro e d h
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> rcases d with ⟨k,l⟩ | ⟨k,l⟩
  all_goals
    have h0 := congrArg (fun p : Grid (2*m+1) => p.1.val) h
    have h1 := congrArg (fun p : Grid (2*m+1) => p.2.val) h
    dsimp [mixed,mixedH,mixedV] at h0 h1
  · congr 1
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · omega
  · omega
  · congr 1
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem faceMixedSite_injective (C : TannerSquares X Q Z F) (m : ℕ) (f : F) :
    Function.Injective (faceMixedSite C m f) := by
  intro e d h
  apply mixed_injective m
  exact face_site_injective C (2*m+1) f (congrArg Subtype.val h)

theorem mixed_not_external (C : TannerSquares X Q Z F) (m : ℕ) (f : F) (e : Edge m) :
    ¬ XExternal C (2*m+1) (faceMixedSite C m f e) := by
  have hu := (mixed_below_Zsides m e).1
  have hv := (mixed_below_Zsides m e).2
  change ¬ (match faceKey C (2*m+1) f (mixed e).1 (mixed e).2 with
    | .oldQ _ => True | .zEdge _ _ _ => True | _ => False)
  unfold faceKey
  split_ifs <;> simp_all

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Q] [Fintype Z] in
theorem mixed_fiber_card_le (C : TannerSquares X Q Z F) (m B : ℕ)
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (v : QSite C (2*m+1)) :
    (Finset.univ.filter (fun fe : F × Edge m => faceMixedSite C m fe.1 fe.2 = v)).card ≤ B := by
  classical
  let s := Finset.univ.filter (fun fe : F × Edge m => faceMixedSite C m fe.1 fe.2 = v)
  by_cases hs : s.Nonempty
  · obtain ⟨fe,hfe⟩ := hs
    have hfev := (Finset.mem_filter.mp hfe).2
    let t := Finset.univ.filter (fun f : F => C.x f = C.x fe.1)
    have hc : s.card ≤ t.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro gd hgd
        change gd.1 ∈ t
        simp only [t,Finset.mem_filter,Finset.mem_univ,true_and]
        exact mixed_owner_eq C m _ _ _ _ ((Finset.mem_filter.mp hgd).2.trans hfev.symm)
      · intro gd hgd hd hhd heq
        apply Prod.ext heq
        have hp := (Finset.mem_filter.mp hgd).2.trans (Finset.mem_filter.mp hhd).2.symm
        have hp' : faceMixedSite C m gd.1 gd.2 = faceMixedSite C m gd.1 hd.2 := by
          simpa only [heq] using hp
        exact faceMixedSite_injective C m gd.1 hp'
    exact hc.trans (by simpa only [t,Fintype.card_subtype] using hB (C.x fe.1))
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change s.card ≤ B
    simp [hz]

/-- Finite incidence count, with bounded actual fibers. -/
theorem weight_pullback_le {A V : Type*} [Fintype A] [Fintype V]
    (g : A → V) (B : ℕ)
    (hB : ∀ v, (Finset.univ.filter (fun a => g a = v)).card ≤ B)
    (w : V → F2) : weight (fun a => w (g a)) ≤ B * weight w := by
  classical
  unfold weight
  calc
    _ = ∑ v ∈ support w, ((support (fun a => w (g a))).filter (fun a => g a = v)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro a ha
      change a ∈ support (fun a => w (g a)) at ha
      change g a ∈ support w
      simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using ha
    _ ≤ ∑ _v ∈ support w, B := by
      apply Finset.sum_le_sum
      intro v _
      apply le_trans (Finset.card_le_card ?_) (hB v)
      intro a ha
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (Finset.mem_filter.mp ha).2
    _ = B * (support w).card := by simp [Nat.mul_comm]

/-- Internal gradient multiplicity is bounded by the original-X face fiber. -/
theorem gradient_weight_le_internal (C : TannerSquares X Q Z F) (m B : ℕ)
    (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (a : XSite C (2*m+1) → F2) :
    weight (fun fe : F × Edge m => gradient (faceCheckPotential C m fe.1 a) fe.2) ≤
      B * weight (fun v : QSite C (2*m+1) =>
        if ¬ XExternal C (2*m+1) v then PhysicalTraceBoundary.boundary C m a v else 0) := by
  classical
  have he : (fun fe : F × Edge m => gradient (faceCheckPotential C m fe.1 a) fe.2) =
      (fun fe : F × Edge m =>
        if ¬ XExternal C (2*m+1) (faceMixedSite C m fe.1 fe.2)
        then PhysicalTraceBoundary.boundary C m a (faceMixedSite C m fe.1 fe.2) else 0) := by
    funext fe
    rw [if_pos (mixed_not_external C m fe.1 fe.2)]
    exact faceCheckPotential_gradient C m fe.1 a fe.2
  rw [he]
  exact weight_pullback_le (fun fe : F × Edge m => faceMixedSite C m fe.1 fe.2) B
    (fun v => by
      convert mixed_fiber_card_le C m B hB v using 1
      congr 1
      congr 1)
    (fun v => if ¬ XExternal C (2*m+1) v then PhysicalTraceBoundary.boundary C m a v else 0)

end Finite
end FractionalDimension.Subdivision.PhysicalGradientCount
