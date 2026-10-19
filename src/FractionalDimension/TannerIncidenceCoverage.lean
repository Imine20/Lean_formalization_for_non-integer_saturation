import FractionalDimension.TannerFullSupport
import FractionalDimension.SubdivisionCommutation
import FractionalDimension.SubdivisionQubitCount

namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision LocalCodes
variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every actual old face occurs in a named sorted Tanner square of EACH
left-right side orientation. This is derived from full local row support and
the already proved exact edgewise pairing, not assumed as carrier surjectivity. -/
theorem every_orientation_square_occurs
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (f : Face G I J) (xb zb : Bool) :
    let C := exactSquares a b invI invJ u v r z hA hB
    ∃ sq : SquareID a b invI invJ u v r z,
      (C.x sq).1=xb ∧ (C.z sq).1=zb ∧ (C.q0 sq=f ∨ C.q1 sq=f) := by
  obtain ⟨hx0,hx1,hz0,hz1⟩ := corner_rows_exist a b invI invJ u v r z hu hv hr hz f
  have hX : ∃ x : Bool×G×U×V, x.1=xb ∧ xEntry a b invI invJ u v x f=1 := by
    cases xb with
    | false => obtain ⟨ui,vi,h⟩ := hx0; exact ⟨(false,f.1,ui,vi),rfl,h⟩
    | true => obtain ⟨ui,vi,h⟩ := hx1; exact ⟨(true,a f.2.1*f.1*b f.2.2,ui,vi),rfl,h⟩
  have hZ : ∃ y : Bool×G×R×ZLoc, y.1=zb ∧ zEntry a b invI invJ r z y f=1 := by
    cases zb with
    | false => obtain ⟨ri,zi,h⟩ := hz0; exact ⟨(false,a f.2.1*f.1,ri,zi),rfl,h⟩
    | true => obtain ⟨ri,zi,h⟩ := hz1; exact ⟨(true,f.1*b f.2.2,ri,zi),rfl,h⟩
  obtain ⟨x,hxb,hx⟩ := hX
  obtain ⟨y,hzb,hy⟩ := hZ
  obtain ⟨⟨sq,s⟩,hmatch,_⟩ := exactSquares_unique_path a b invI invJ u v r z hA hB x f y hx hy
  refine ⟨sq,(congrArg Prod.fst hmatch.1).trans hxb,
    (congrArg Prod.fst hmatch.2.1).trans hzb,?_⟩
  have hq := hmatch.2.2
  fin_cases s
  · exact Or.inl (by simpa only [qCorner,ite_true] using hq)
  · exact Or.inr (by simpa [qCorner] using hq)

end FractionalDimension.TannerSubdivision