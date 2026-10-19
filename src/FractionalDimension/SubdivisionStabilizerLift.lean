import FractionalDimension.SubdivisionLift
import FractionalDimension.SubdivisionCommutation

/-!
# Explicit outer chain maps for the actual square subdivision

A physical X check belongs to its original X vertex: old checks and X-edge
checks use that vertex ID, while a strict interior check uses its face's X ID.
The dual map uses the original Z ID. These are explicit linear maps, rather
than stabilizer-preservation or homology conclusions supplied as hypotheses.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def xCheckValue (C : TannerSquares X Q Z F) (L : ℕ) (c : X → F2) (x : XSite C L) : F2 :=
  match siteKey C L x.val with
  | .oldX ox => c ox
  | .xEdge ox _ _ => c ox
  | .interior f _ _ => c (C.x f)
  | _ => 0

def zCheckValue (C : TannerSquares X Q Z F) (L : ℕ) (c : Z → F2) (z : ZSite C L) : F2 :=
  match siteKey C L z.val with
  | .oldZ oz => c oz
  | .zEdge oz _ _ => c oz
  | .interior f _ _ => c (C.z f)
  | _ => 0

/-- The explicit X-check coefficient map F2. -/
def liftChecksX (C : TannerSquares X Q Z F) (L : ℕ) :
    (X → F2) →ₗ[F2] (XSite C L → F2) where
  toFun := xCheckValue C L
  map_add' u v := by
    funext x
    cases hk : siteKey C L x.val <;> simp [xCheckValue, hk]
  map_smul' a u := by
    funext x
    cases hk : siteKey C L x.val <;> simp [xCheckValue, hk]

/-- The explicit dual Z-check coefficient map. -/
def liftChecksZ (C : TannerSquares X Q Z F) (L : ℕ) :
    (Z → F2) →ₗ[F2] (ZSite C L → F2) where
  toFun := zCheckValue C L
  map_add' u v := by
    funext z
    cases hk : siteKey C L z.val <;> simp [zCheckValue, hk]
  map_smul' a u := by
    funext z
    cases hk : siteKey C L z.val <;> simp [zCheckValue, hk]

@[simp] theorem liftChecksX_oldX (C : TannerSquares X Q Z F) (L : ℕ) (c : X → F2) (x : X) :
    liftChecksX C L c ⟨site C L (.oldX x), rfl⟩ = c x := rfl

@[simp] theorem liftChecksZ_oldZ (C : TannerSquares X Q Z F) (L : ℕ) (c : Z → F2) (z : Z) :
    liftChecksZ C L c ⟨site C L (.oldZ z), rfl⟩ = c z := rfl

theorem liftChecksX_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (liftChecksX C L) := by
  intro c d h
  funext x
  exact congrFun h ⟨site C L (.oldX x), rfl⟩

theorem liftChecksZ_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (liftChecksZ C L) := by
  intro c d h
  funext z
  exact congrFun h ⟨site C L (.oldZ z), rfl⟩

/-- Every X-colored check of a named grid receives the face's original X coefficient. -/
theorem liftChecksX_face (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (c : X → F2) (x : XSite C L) (f : F) (p : Grid L)
    (hx : x.val = site C L (.face f p)) : liftChecksX C L c x = c (C.x f) := by
  have hp : gridLevel p.1 p.2 = 0 := by
    rw [← level_face_site C L hodd f p, ← hx]
    exact x.property
  obtain ⟨hpu, hpv⟩ := (gridLevel_zero_iff _ _).mp hp
  change xCheckValue C L c x = _
  unfold xCheckValue
  rw [hx, siteKey_site]
  change (match faceKey C L f p.1 p.2 with
    | .oldX ox => c ox
    | .xEdge ox _ _ => c ox
    | .interior g _ _ => c (C.x g)
    | _ => 0) = _
  unfold faceKey
  split_ifs <;> first | rfl | omega

/-- The dual face coefficient identity holds on every physical Z-colored grid check. -/
theorem liftChecksZ_face (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (c : Z → F2) (z : ZSite C L) (f : F) (p : Grid L)
    (hz : z.val = site C L (.face f p)) : liftChecksZ C L c z = c (C.z f) := by
  have hp : gridLevel p.1 p.2 = 2 := by
    rw [← level_face_site C L hodd f p, ← hz]
    exact z.property
  obtain ⟨hpu, hpv⟩ := (gridLevel_two_iff _ _).mp hp
  change zCheckValue C L c z = _
  unfold zCheckValue
  rw [hz, siteKey_site]
  change (match faceKey C L f p.1 p.2 with
    | .oldZ oz => c oz
    | .zEdge oz _ _ => c oz
    | .interior g _ _ => c (C.z g)
    | _ => 0) = _
  unfold faceKey
  split_ifs <;> first | rfl | omega

theorem liftChecksX_xEdge (C : TannerSquares X Q Z F) (L : ℕ) (c : X → F2)
    (x : XSite C L) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hx : x.val = site C L (.xEdge e t)) : liftChecksX C L c x = c e.val.1 := by
  change xCheckValue C L c x = _
  simp [xCheckValue, hx, rawKey, ne_of_gt ht0, ne_of_lt htL]

theorem liftChecksZ_zEdge (C : TannerSquares X Q Z F) (L : ℕ) (c : Z → F2)
    (z : ZSite C L) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hz : z.val = site C L (.zEdge e t)) : liftChecksZ C L c z = c e.val.1 := by
  change zCheckValue C L c z = _
  simp [zCheckValue, hz, rawKey, ne_of_gt ht0, ne_of_lt htL]

end FractionalDimension.Subdivision