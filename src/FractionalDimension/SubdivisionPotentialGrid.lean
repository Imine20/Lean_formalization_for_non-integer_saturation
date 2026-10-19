import FractionalDimension.SubdivisionPotentialTrace

/-! Actual face coefficient grids and their physical internal gradients. -/
namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*}
open RectangleTrace

def faceCheckSite (C : TannerSquares X Q Z F) (m : ℕ) (f : F)
    (p : CheckGrid m) : XSite C (2*m+1) :=
  ⟨site C (2*m+1) (.face f (checkEmbed m p)),
    (level_face_site C (2*m+1) (by omega) f _).trans (checkEmbed_level m p)⟩

def faceCheckPotential (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2*m+1) → F2) (p : CheckGrid m) : F2 :=
  a (faceCheckSite C m f p)

theorem gridCoefficient_faceCheckPotential (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2*m+1) → F2) :
    gridCoefficient (faceCheckPotential C m f a) = faceXRestriction C (2*m+1) (by omega) f a := by
  funext q
  by_cases hp : gridLevel q.1 q.2 = 0
  · simp only [gridCoefficient, hp, ↓reduceIte, faceXRestriction, ↓reduceDIte,
      faceCheckPotential]
    apply congrArg a
    apply Subtype.ext
    apply congrArg (fun p : Grid (2*m+1) => site C (2*m+1) (.face f p))
    have he := (gridLevel_zero_iff _ _).mp hp
    apply Prod.ext <;> apply Fin.ext
    · change 2*((q.1 : ℕ)/2) = (q.1 : ℕ)
      omega
    · change 2*((q.2 : ℕ)/2) = (q.2 : ℕ)
      omega
  · simp [gridCoefficient, faceXRestriction, hp]

theorem mixed_gridLevel_one (m : ℕ) (e : Edge m) :
    gridLevel (mixed e).1 (mixed e).2 = 1 := by
  cases e <;> simp [mixed,mixedH,mixedV,gridLevel,Nat.add_mod]

theorem mixed_below_Zsides (m : ℕ) (e : Edge m) :
    ((mixed e).1 : ℕ) < 2*m+1 ∧ ((mixed e).2 : ℕ) < 2*m+1 := by
  cases e with
  | inl e =>
    have := e.1.isLt
    have := e.2.isLt
    dsimp [mixed,mixedH]
    omega
  | inr e =>
    have := e.1.isLt
    have := e.2.isLt
    dsimp [mixed,mixedV]
    omega

def faceMixedSite (C : TannerSquares X Q Z F) (m : ℕ) (f : F)
    (e : Edge m) : QSite C (2*m+1) :=
  ⟨site C (2*m+1) (.face f (mixed e)),
    (level_face_site C (2*m+1) (by omega) f _).trans (mixed_gridLevel_one m e)⟩

/-- A constant gauge on one original X-check is exactly constant on every check
of each incident named physical face. -/
theorem faceCheckPotential_gauge (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2*m+1) → F2) (b : X → F2) :
    faceCheckPotential C m f (a + liftChecksX C (2*m+1) b) =
      fun p => faceCheckPotential C m f a p + b (C.x f) := by
  funext p
  change a (faceCheckSite C m f p) + liftChecksX C (2*m+1) b (faceCheckSite C m f p) = _
  rw [liftChecksX_face C (2*m+1) (by omega) b _ f (checkEmbed m p) rfl]
  rfl

/-- Canonical lifted X words vanish at every internal gradient position. -/
theorem liftX_face_below_Zsides_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (u : Q → F2) (v : QSite C L) (f : F) (p : Grid L)
    (hp : v.val = site C L (.face f p))
    (hu : (p.1 : ℕ) < L) (hv : (p.2 : ℕ) < L) : liftX C L u v = 0 := by
  change liftXValue C L u v = 0
  unfold liftXValue
  rw [hp,siteKey_site]
  change (match faceKey C L f p.1 p.2 with
    | .oldQ q => u q
    | .zEdge _ q _ => u q
    | _ => 0) = 0
  unfold faceKey
  split_ifs <;> first | rfl | omega

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The entire rectangle gradient is the actual physical HX-transpose boundary,
including deduplicated original X-edge data. -/
theorem faceCheckPotential_gradient (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (a : XSite C (2*m+1) → F2) (e : Edge m) :
    gradient (faceCheckPotential C m f a) e =
      ∑ x : XSite C (2*m+1), HXsub C (2*m+1) x (faceMixedSite C m f e) * a x := by
  calc
    _ = SquareGridCleaning.delta (gridCoefficient (faceCheckPotential C m f a)) (mixed e) :=
      (delta_mixed _ e).symm
    _ = SquareGridCleaning.delta (faceXRestriction C (2*m+1) (by omega) f a) (mixed e) := by
      rw [gridCoefficient_faceCheckPotential]
    _ = _ := (faceXRestriction_delta_internal C (2*m+1) (by omega) f a
      (faceMixedSite C m f e) (mixed e) rfl
      (mixed_below_Zsides m e).1 (mixed_below_Zsides m e).2).symm

end Finite
end FractionalDimension.Subdivision