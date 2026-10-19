import FractionalDimension.SubdivisionCheckRelations
import FractionalDimension.SubdivisionZCheckRelations
import FractionalDimension.SubdivisionHomology

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Restriction of physical X-check coefficients to the original X checks. -/
def projectChecksX (C : TannerSquares X Q Z F) (L : ℕ) :
    (XSite C L → F2) →ₗ[F2] (X → F2) where
  toFun a := fun x => a ⟨site C L (.oldX x), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The corresponding restriction on physical Z-check coefficients. -/
def projectChecksZ (C : TannerSquares X Q Z F) (L : ℕ) :
    (ZSite C L → F2) →ₗ[F2] (Z → F2) where
  toFun a := fun z => a ⟨site C L (.oldZ z), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual F2 map restricted to original X-check relations. -/
def liftXOnRelations (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.transpose C.HX).mulVecLin →ₗ[F2]
      LinearMap.ker (HXsub C L).transpose.mulVecLin where
  toFun c := ⟨liftChecksX C L c.val, by
    change (HXsub C L).transpose.mulVec (liftChecksX C L c.val) = 0
    rw [liftChecksX_boundary C hpaths L hodd]
    have hc : (Matrix.transpose C.HX).mulVec c.val = 0 := c.property
    rw [hc, LinearMap.map_zero]⟩
  map_add' a b := Subtype.ext ((liftChecksX C L).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((liftChecksX C L).map_smul c a.val)

/-- The actual dual F2 map restricted to Z-check relations. -/
def liftZOnRelations (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.transpose C.HZ).mulVecLin →ₗ[F2]
      LinearMap.ker (HZsub C L).transpose.mulVecLin where
  toFun c := ⟨liftChecksZ C L c.val, by
    change (HZsub C L).transpose.mulVec (liftChecksZ C L c.val) = 0
    rw [liftChecksZ_boundary C hpaths L hodd]
    have hc : (Matrix.transpose C.HZ).mulVec c.val = 0 := c.property
    rw [hc, LinearMap.map_zero]⟩
  map_add' a b := Subtype.ext ((liftChecksZ C L).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((liftChecksZ C L).map_smul c a.val)

/-- A physical X-check relation restricts to a genuine original relation. -/
theorem projectChecksX_maps_relations (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (a : LinearMap.ker (HXsub C L).transpose.mulVecLin) :
    (Matrix.transpose C.HX).mulVec (projectChecksX C L a.val) = 0 := by
  have hrel : ∀ v : QSite C L, (∑ x : XSite C L, HXsub C L x v * a.val x) = 0 := by
    intro v
    exact congrFun a.property v
  have ha := relation_Xcoeff_liftChecks C L hodd a.val hrel
  have hzero : (HXsub C L).transpose.mulVec (liftChecksX C L (projectChecksX C L a.val)) = 0 := by
    change (HXsub C L).transpose.mulVec (liftChecksX C L (fun x => a.val ⟨site C L (.oldX x), rfl⟩)) = 0
    rw [← ha]
    exact a.property
  rw [liftChecksX_boundary C hpaths L hodd] at hzero
  apply liftX_injective C L
  simpa only [LinearMap.map_zero] using hzero

/-- The same genuine original-relation recovery in the Z sector. -/
theorem projectChecksZ_maps_relations (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (a : LinearMap.ker (HZsub C L).transpose.mulVecLin) :
    (Matrix.transpose C.HZ).mulVec (projectChecksZ C L a.val) = 0 := by
  have hrel : ∀ v : QSite C L, (∑ z : ZSite C L, HZsub C L z v * a.val z) = 0 := by
    intro v
    exact congrFun a.property v
  have ha := relation_Zcheck_coeff C L hodd a.val hrel
  have hzero : (HZsub C L).transpose.mulVec (liftChecksZ C L (projectChecksZ C L a.val)) = 0 := by
    change (HZsub C L).transpose.mulVec (liftChecksZ C L (fun z => a.val ⟨site C L (.oldZ z), rfl⟩)) = 0
    rw [← ha]
    exact a.property
  rw [liftChecksZ_boundary C hpaths L hodd] at hzero
  apply liftZ_injective C L
  simpa only [LinearMap.map_zero] using hzero

/-- An explicit linear equivalence of full original and physical X-check
relation kernels. Its inverse is evaluation on the actual original checks. -/
def xRelationEquiv (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.transpose C.HX).mulVecLin ≃ₗ[F2]
      LinearMap.ker (HXsub C L).transpose.mulVecLin where
  toFun := liftXOnRelations C hpaths L hodd
  invFun a := ⟨projectChecksX C L a.val, projectChecksX_maps_relations C hpaths L hodd a⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rfl
  right_inv a := by
    apply Subtype.ext
    exact (relation_Xcoeff_liftChecks C L hodd a.val (fun v => congrFun a.property v)).symm
  map_add' c d := (liftXOnRelations C hpaths L hodd).map_add c d
  map_smul' c d := (liftXOnRelations C hpaths L hodd).map_smul c d

/-- The explicit dual equivalence of all Z-check relation kernels. -/
def zRelationEquiv (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.transpose C.HZ).mulVecLin ≃ₗ[F2]
      LinearMap.ker (HZsub C L).transpose.mulVecLin where
  toFun := liftZOnRelations C hpaths L hodd
  invFun a := ⟨projectChecksZ C L a.val, projectChecksZ_maps_relations C hpaths L hodd a⟩
  left_inv c := by
    apply Subtype.ext
    funext z
    rfl
  right_inv a := by
    apply Subtype.ext
    exact (relation_Zcheck_coeff C L hodd a.val (fun v => congrFun a.property v)).symm
  map_add' c d := (liftZOnRelations C hpaths L hodd).map_add c d
  map_smul' c d := (liftZOnRelations C hpaths L hodd).map_smul c d

end FractionalDimension.Subdivision