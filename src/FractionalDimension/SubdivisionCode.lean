import FractionalDimension.FiniteCSS
import FractionalDimension.SubdivisionCommutation
import FractionalDimension.SubdivisionQubitCount

/-! The actual subdivided CSS stabilizer and its full original presentation. -/
namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

noncomputable def codeOfUniquePaths (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q*C.HZ z q)=0)
    (hpaths : ∀ x q z, C.HX x q=1 → C.HZ z q=1 →
      ∃! p : F×Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L%2=1) : BinaryStabilizer (Fintype.card (QSite C L)) :=
  FiniteCSS.code (HXsub C L) (HZsub C L)
    (physical_matrices_commute_of_unique_paths C horth hpaths L hodd)

noncomputable def presentationOfUniquePaths (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q*C.HZ z q)=0)
    (hpaths : ∀ x q z, C.HX x q=1 → C.HZ z q=1 →
      ∃! p : F×Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L%2=1) :
    GeneratingPresentation (codeOfUniquePaths C horth hpaths L hodd) :=
  FiniteCSS.presentation (HXsub C L) (HZsub C L)
    (physical_matrices_commute_of_unique_paths C horth hpaths L hodd)

end FractionalDimension.Subdivision

namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision

variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The code uses exactly the actual deduplicated physical matrices and actual
physical QSite labels. Commutation is proved, not an input to this constructor. -/
noncomputable def subdividedCode
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (L : ℕ) (hodd : L%2=1) :
    BinaryStabilizer (Fintype.card (QSite (exactSquares a b invI invJ u v r z hA hB) L)) :=
  FiniteCSS.code (physicalXMatrix a b invI invJ u v r z hA hB L)
    (physicalZMatrix a b invI invJ u v r z hA hB L)
    (exact_physical_matrices_commute a b invI invJ u v r z hA hB L hodd)

/-- Every named original subdivided X and Z row is retained, with no filtering
of dependent or zero original rows and no change of physical qubit set. -/
noncomputable def subdividedPresentation
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (L : ℕ) (hodd : L%2=1) :
    GeneratingPresentation (subdividedCode a b invI invJ u v r z hA hB L hodd) :=
  FiniteCSS.presentation (physicalXMatrix a b invI invJ u v r z hA hB L)
    (physicalZMatrix a b invI invJ u v r z hA hB L)
    (exact_physical_matrices_commute a b invI invJ u v r z hA hB L hodd)

/-- The constructor's physical qubit count is the proved quotient count. -/
theorem subdivided_physical_count
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (L : ℕ) (hodd : L%2=1) :
    let C := exactSquares a b invI invJ u v r z hA hB
    Fintype.card (QSite C L)=Fintype.card (Face G I J)+
      ((L-1)/2)*(Fintype.card (XEdge C)+Fintype.card (ZEdge C))+
      ((L-1)^2/2)*Fintype.card (SquareID a b invI invJ u v r z) :=
  qSite_card _ L hodd

end FractionalDimension.TannerSubdivision