import FractionalDimension.SubdivisionChainMap
import FractionalDimension.SubdivisionLiftPairing
import FractionalDimension.CSSHomology

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace FractionalDimension.Subdivision
universe u
variable {X Q Z F : Type u} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Actual X-sector cycles modulo the complete original row boundary range. -/
abbrev finiteXQuotient (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :=
  LinearMap.ker HZ.mulVecLin ⧸
    (LinearMap.range HX.transpose.mulVecLin).comap (LinearMap.ker HZ.mulVecLin).subtype

abbrev finiteZQuotient (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :=
  finiteXQuotient HZ HX

omit [Fintype X] [Fintype Z] [Fintype F] in
theorem finite_transpose_orthogonal (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX * HZ.transpose = 0) : HZ * HX.transpose = 0 := by
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht

/-- The standard Mathlib short complex on the actual finite physical labels. -/
def finiteXComplex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX * HZ.transpose = 0) : ShortComplex (ModuleCat F2) :=
  ShortComplex.moduleCatMk HX.transpose.mulVecLin HZ.mulVecLin (by
    rw [← Matrix.mulVecLin_mul, finite_transpose_orthogonal HX HZ h, Matrix.mulVecLin_zero])

omit [Fintype Z] in
theorem finiteXBoundaries_eq (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX * HZ.transpose = 0) :
    LinearMap.range (finiteXComplex HX HZ h).moduleCatToCycles =
      (LinearMap.range HX.transpose.mulVecLin).comap (LinearMap.ker HZ.mulVecLin).subtype := by
  ext w
  constructor
  · rintro ⟨c, hc⟩
    change w.val ∈ LinearMap.range HX.transpose.mulVecLin
    exact ⟨c, congrArg Subtype.val hc⟩
  · intro hw
    change w.val ∈ LinearMap.range HX.transpose.mulVecLin at hw
    obtain ⟨c, hc⟩ := hw
    exact ⟨c, Subtype.ext hc⟩

/-- The quotient used below is the actual Mathlib categorical homology. -/
noncomputable def finiteXHomologyEquiv (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX * HZ.transpose = 0) :
    (finiteXComplex HX HZ h).homology ≃ₗ[F2] finiteXQuotient HX HZ :=
  (finiteXComplex HX HZ h).moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (finiteXBoundaries_eq HX HZ h))

/-- The explicit middle map descends to X homology by the proved outer chain identity. -/
noncomputable def liftXQuotient (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    finiteXQuotient C.HX C.HZ →ₗ[F2] finiteXQuotient (HXsub C L) (HZsub C L) :=
  Submodule.mapQ _ _ (liftXOnCycles C L hodd) (by
    intro w hw
    exact liftX_maps_boundaries C hpaths L hodd hw)

/-- The dual middle map descends to Z homology. -/
noncomputable def liftZQuotient (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    finiteZQuotient C.HX C.HZ →ₗ[F2] finiteZQuotient (HXsub C L) (HZsub C L) :=
  Submodule.mapQ _ _ (liftZOnCycles C L hodd) (by
    intro w hw
    exact liftZ_maps_boundaries C hpaths L hodd hw)

@[simp] theorem liftXQuotient_mk (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (w : LinearMap.ker (Matrix.mulVecLin (C.HZ : Matrix Z Q F2))) :
    liftXQuotient C hpaths L hodd (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (liftXOnCycles C L hodd w) := rfl

@[simp] theorem liftZQuotient_mk (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (w : LinearMap.ker (Matrix.mulVecLin (C.HX : Matrix X Q F2))) :
    liftZQuotient C hpaths L hodd (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (liftZOnCycles C L hodd w) := rfl

omit [Fintype Q] [Fintype Z] [Fintype F] in
theorem range_transpose_eq_matrixRowSpan (H : Matrix X Q F2) :
    LinearMap.range H.transpose.mulVecLin = matrixRowSpan H := by
  rw [Matrix.range_mulVecLin]
  rfl

/-- The actual X homology map is injective, by the preserved finite pairing
and the separately proved reflection of full named row boundaries. -/
theorem liftXQuotient_injective (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) : Function.Injective (liftXQuotient C hpaths L hodd) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro a
    refine Submodule.Quotient.induction_on _ a (fun w hw => ?_)
    change Submodule.Quotient.mk (liftXOnCycles C L hodd w) = 0 at hw
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hphys := (Submodule.Quotient.mk_eq_zero _).mp hw
    change liftX C L w.val ∈ LinearMap.range (HXsub C L).transpose.mulVecLin at hphys
    change w.val ∈ LinearMap.range (Matrix.transpose C.HX).mulVecLin
    rw [range_transpose_eq_matrixRowSpan] at hphys ⊢
    exact liftX_reflects_rowSpan C L hodd w.val hphys
  · exact bot_le

/-- The actual dual Z homology map is injective as well. -/
theorem liftZQuotient_injective (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) : Function.Injective (liftZQuotient C hpaths L hodd) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro a
    refine Submodule.Quotient.induction_on _ a (fun w hw => ?_)
    change Submodule.Quotient.mk (liftZOnCycles C L hodd w) = 0 at hw
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hphys := (Submodule.Quotient.mk_eq_zero _).mp hw
    change liftZ C L w.val ∈ LinearMap.range (HZsub C L).transpose.mulVecLin at hphys
    change w.val ∈ LinearMap.range (Matrix.transpose C.HZ).mulVecLin
    rw [range_transpose_eq_matrixRowSpan] at hphys ⊢
    exact liftZ_reflects_rowSpan C L hodd w.val hphys
  · exact bot_le

end FractionalDimension.Subdivision