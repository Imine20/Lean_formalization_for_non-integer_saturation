import FractionalDimension.TannerSubdivision

namespace FractionalDimension.TannerSubdivision
open TannerSeed TannerSubdivisionFibers Subdivision
variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Exact sorted pairing retains the same original occurrence-labelled edge. -/
theorem exactSquares_shared_edge_tag
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (sq : SquareID a b invI invJ u v r z) :
    let C := exactSquares a b invI invJ u v r z hA hB
    fullSharedEdgeTag (C.x sq) (C.z sq) (C.q0 sq)=
      fullSharedEdgeTag (C.x sq) (C.z sq) (C.q1 sq) := by
  letI : LinearOrder (Face G I J) := faceLabelOrder
  let A := FiberCommon (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
    fullSharedEdgeTag sq.1 sq.2.1 sq.2.2.1
  let he := full_shared_edge_card_even a b invI invJ u v r z hA hB sq.1 sq.2.1 sq.2.2.1
  have h0 := (sortedPairEquiv A he (sq.2.2.2,0)).property.2.2
  have h1 := (sortedPairEquiv A he (sq.2.2.2,1)).property.2.2
  exact h0.trans h1.symm

/-- Equal check parts retain the precise I-occurrence across both halves. -/
theorem exactSquares_same_I_of_parts_eq
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (sq : SquareID a b invI invJ u v r z)
    (h : ((exactSquares a b invI invJ u v r z hA hB).x sq).1=
      ((exactSquares a b invI invJ u v r z hA hB).z sq).1) :
    ((exactSquares a b invI invJ u v r z hA hB).q0 sq).2.1=
      ((exactSquares a b invI invJ u v r z hA hB).q1 sq).2.1 := by
  have he := exactSquares_shared_edge_tag a b invI invJ u v r z hA hB sq
  simp only [fullSharedEdgeTag,sharedEdgeTag,h,ite_true,Sum.map_inl,Sum.inl.injEq,
    Prod.mk.injEq] at he
  exact he.2

/-- Opposite check parts retain the precise J-occurrence across both halves. -/
theorem exactSquares_same_J_of_parts_ne
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (sq : SquareID a b invI invJ u v r z)
    (h : ((exactSquares a b invI invJ u v r z hA hB).x sq).1≠
      ((exactSquares a b invI invJ u v r z hA hB).z sq).1) :
    ((exactSquares a b invI invJ u v r z hA hB).q0 sq).2.2=
      ((exactSquares a b invI invJ u v r z hA hB).q1 sq).2.2 := by
  have he := exactSquares_shared_edge_tag a b invI invJ u v r z hA hB sq
  simp only [fullSharedEdgeTag,sharedEdgeTag,h,ite_false,Sum.map_inr,Sum.inr.injEq,
    Prod.mk.injEq] at he
  exact he.2

end FractionalDimension.TannerSubdivision
