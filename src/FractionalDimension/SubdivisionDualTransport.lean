import FractionalDimension.SubdivisionDual

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def dualWordLinearEquiv (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    (QSite C L → F2) ≃ₗ[F2] (QSite (dualSquares C) L → F2) where
  toFun := dualWord C L hodd
  invFun w q := w (qSiteDualEquiv C L hodd q)
  left_inv w := by funext q; simp [dualWord]
  right_inv w := by funext q; simp [dualWord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualWord_HXrow (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (x : XSite C L) : dualWord C L hodd (HXsub C L x) =
      HZsub (dualSquares C) L (xSiteDualEquiv C L hodd x) := by
  funext v
  obtain ⟨q, rfl⟩ := (qSiteDualEquiv C L hodd).surjective v
  rw [dualWord_apply, HXsub_dual]

theorem dualWord_HZrow (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (z : ZSite C L) : dualWord C L hodd (HZsub C L z) =
      HXsub (dualSquares C) L (zSiteDualEquiv C L hodd z) := by
  funext v
  obtain ⟨q, rfl⟩ := (qSiteDualEquiv C L hodd).surjective v
  rw [dualWord_apply, HZsub_dual]

theorem dual_HX_rowSpan (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Submodule.map (dualWordLinearEquiv C L hodd).toLinearMap
      (Submodule.span F2 (Set.range (HXsub C L))) =
        Submodule.span F2 (Set.range (HZsub (dualSquares C) L)) := by
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨xSiteDualEquiv C L hodd x, (dualWord_HXrow C L hodd x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (xSiteDualEquiv C L hodd).surjective y
    exact ⟨HXsub C L x, ⟨x, rfl⟩, dualWord_HXrow C L hodd x⟩

theorem dual_HZ_rowSpan (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Submodule.map (dualWordLinearEquiv C L hodd).toLinearMap
      (Submodule.span F2 (Set.range (HZsub C L))) =
        Submodule.span F2 (Set.range (HXsub (dualSquares C) L)) := by
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨zSiteDualEquiv C L hodd z, (dualWord_HZrow C L hodd z).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (zSiteDualEquiv C L hodd).surjective y
    exact ⟨HZsub C L z, ⟨z, rfl⟩, dualWord_HZrow C L hodd z⟩

end FractionalDimension.Subdivision
