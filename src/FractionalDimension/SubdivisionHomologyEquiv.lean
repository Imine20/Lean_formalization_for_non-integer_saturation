import FractionalDimension.SubdivisionRelationEquiv
import FractionalDimension.FiniteCSSHomologyDimension
import FractionalDimension.SubdivisionCheckCount

/-!
# Actual homology equivalence under odd square subdivision

The equal-dimension statement uses the proved quotient site counts and the
explicit equivalences of complete check-relation kernels. It has no Euler,
rank-preservation or homology-equivalence input. The resulting equivalence
uses the previously constructed genuine middle map on homology.
-/

namespace FractionalDimension.Subdivision
universe u
variable {X Q Z F : Type u} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Exact X-homology dimension preservation for the actual glued subdivision. -/
theorem physicalXQuotient_finrank_eq (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    Module.finrank F2 (finiteXQuotient C.HX C.HZ) =
      Module.finrank F2 (finiteXQuotient (HXsub C L) (HZsub C L)) := by
  exact finiteXQuotient_finrank_eq_of_euler C.HX C.HZ (HXsub C L) (HZsub C L)
    (by ext x z; exact horth x z) (physical_matrices_commute_of_unique_paths C horth hpaths L hodd)
    (subdivision_euler_identity C L hodd)
    (xRelationEquiv C hpaths L hodd).finrank_eq (zRelationEquiv C hpaths L hodd).finrank_eq

/-- Exact dual Z-homology dimension preservation. -/
theorem physicalZQuotient_finrank_eq (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    Module.finrank F2 (finiteZQuotient C.HX C.HZ) =
      Module.finrank F2 (finiteZQuotient (HXsub C L) (HZsub C L)) := by
  have hphys := physical_matrices_commute_of_unique_paths C horth hpaths L hodd
  have hEuler := subdivision_euler_identity C L hodd
  have hEuler' : (Fintype.card (QSite C L) : ℤ) - Fintype.card (ZSite C L) - Fintype.card (XSite C L) =
      (Fintype.card Q : ℤ) - Fintype.card Z - Fintype.card X := by omega
  exact finiteXQuotient_finrank_eq_of_euler C.HZ C.HX (HZsub C L) (HXsub C L)
    (finite_transpose_orthogonal C.HX C.HZ (by ext x z; exact horth x z))
    (finite_transpose_orthogonal (HXsub C L) (HZsub C L) hphys) hEuler'
    (zRelationEquiv C hpaths L hodd).finrank_eq (xRelationEquiv C hpaths L hodd).finrank_eq

/-- The explicit middle map is a genuine linear equivalence on X homology. -/
noncomputable def subdivisionXHomologyEquiv (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    finiteXQuotient C.HX C.HZ ≃ₗ[F2] finiteXQuotient (HXsub C L) (HZsub C L) :=
  LinearEquiv.ofBijective (liftXQuotient C hpaths L hodd)
    ⟨liftXQuotient_injective C hpaths L hodd,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (physicalXQuotient_finrank_eq C horth hpaths L hodd)).mp
          (liftXQuotient_injective C hpaths L hodd)⟩

/-- The same actual map gives the dual Z-homology equivalence. -/
noncomputable def subdivisionZHomologyEquiv (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    finiteZQuotient C.HX C.HZ ≃ₗ[F2] finiteZQuotient (HXsub C L) (HZsub C L) :=
  LinearEquiv.ofBijective (liftZQuotient C hpaths L hodd)
    ⟨liftZQuotient_injective C hpaths L hodd,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (physicalZQuotient_finrank_eq C horth hpaths L hodd)).mp
          (liftZQuotient_injective C hpaths L hodd)⟩

end FractionalDimension.Subdivision