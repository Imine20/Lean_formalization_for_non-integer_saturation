import FractionalDimension.TannerIncidenceCoverage

namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision LocalCodes
variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- An actual supported X incidence is retained in a named paired face. -/
theorem supported_x_occurs
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (x : Bool×G×U×V) (f : Face G I J)
    (hx : xEntry a b invI invJ u v x f=1) :
    let C := exactSquares a b invI invJ u v r z hA hB
    ∃ sq : SquareID a b invI invJ u v r z,
      C.x sq=x ∧ (C.q0 sq=f ∨ C.q1 sq=f) := by
  obtain ⟨ri,hri⟩ := hr (invI f.2.1)
  obtain ⟨zi,hzi⟩ := hz f.2.2
  let y : Bool×G×R×ZLoc := (false,a f.2.1*f.1,ri,zi)
  have hy : zEntry a b invI invJ r z y f=1 := by
    simp [y,zEntry,z10,hri,hzi]
  obtain ⟨⟨sq,s⟩,hmatch,_⟩ := exactSquares_unique_path a b invI invJ u v r z hA hB x f y hx hy
  refine ⟨sq,hmatch.1,?_⟩
  have hq := hmatch.2.2
  fin_cases s
  · exact Or.inl (by simpa only [qCorner,ite_true] using hq)
  · exact Or.inr (by simpa [qCorner] using hq)

/-- An actual supported Z incidence is retained in a named paired face. -/
theorem supported_z_occurs
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (y : Bool×G×R×ZLoc) (f : Face G I J)
    (hy : zEntry a b invI invJ r z y f=1) :
    let C := exactSquares a b invI invJ u v r z hA hB
    ∃ sq : SquareID a b invI invJ u v r z,
      C.z sq=y ∧ (C.q0 sq=f ∨ C.q1 sq=f) := by
  obtain ⟨ui,hui⟩ := hu f.2.1
  obtain ⟨vi,hvi⟩ := hv f.2.2
  let x : Bool×G×U×V := (false,f.1,ui,vi)
  have hx : xEntry a b invI invJ u v x f=1 := by
    simp [x,xEntry,x00,hui,hvi]
  obtain ⟨⟨sq,s⟩,hmatch,_⟩ := exactSquares_unique_path a b invI invJ u v r z hA hB x f y hx hy
  refine ⟨sq,hmatch.2.1,?_⟩
  have hq := hmatch.2.2
  fin_cases s
  · exact Or.inl (by simpa only [qCorner,ite_true] using hq)
  · exact Or.inr (by simpa [qCorner] using hq)

/-- Coverage of all actual original incidence edges follows from local full
support and exact sorted pairing; it is not an additional construction input. -/
theorem exactSquares_faceEdgeCovered
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    FaceEdgeCovered (exactSquares a b invI invJ u v r z hA hB) := by
  constructor
  · intro e
    obtain ⟨sq,hx,hq⟩ := supported_x_occurs a b invI invJ u v r z hA hB hr hz
      e.val.1 e.val.2 e.property
    refine ⟨sq,?_⟩
    rcases hq with hq | hq
    · exact Or.inl (Prod.ext hx.symm hq.symm)
    · exact Or.inr (Prod.ext hx.symm hq.symm)
  · intro e
    obtain ⟨sq,hzq,hq⟩ := supported_z_occurs a b invI invJ u v r z hA hB hu hv
      e.val.1 e.val.2 e.property
    refine ⟨sq,?_⟩
    rcases hq with hq | hq
    · exact Or.inl (Prod.ext hzq.symm hq.symm)
    · exact Or.inr (Prod.ext hzq.symm hq.symm)

end FractionalDimension.TannerSubdivision
