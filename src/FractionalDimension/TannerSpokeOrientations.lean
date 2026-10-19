import FractionalDimension.TannerEdgeCoverage

/-!
# Both original face orientations occur along every physical spoke

The incident check is fixed. Full support of the opposite local rows supplies
both opposite check colors, and exact sorted pairing retains the old data.
-/

namespace FractionalDimension.TannerSubdivision

open TannerSeed Subdivision LocalCodes

variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem supported_x_orientation_occurs
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (x : Bool×G×U×V) (old : Face G I J) (zb : Bool)
    (hx : xEntry a b invI invJ u v x old=1) :
    let C := exactSquares a b invI invJ u v r z hA hB
    ∃ sq : SquareID a b invI invJ u v r z,
      C.x sq=x ∧ (C.z sq).1=zb ∧ (C.q0 sq=old ∨ C.q1 sq=old) := by
  have hex : ∃ y : Bool×G×R×ZLoc,
      y.1=zb ∧ zEntry a b invI invJ r z y old=1 := by
    cases zb
    · obtain ⟨ri,hri⟩ := hr (invI old.2.1)
      obtain ⟨zi,hzi⟩ := hz old.2.2
      exact ⟨(false,a old.2.1*old.1,ri,zi),rfl,by simp [zEntry,z10,hri,hzi]⟩
    · obtain ⟨ri,hri⟩ := hr old.2.1
      obtain ⟨zi,hzi⟩ := hz (invJ old.2.2)
      exact ⟨(true,old.1*b old.2.2,ri,zi),rfl,by simp [zEntry,z01,hri,hzi]⟩
  obtain ⟨y,hyb,hy⟩ := hex
  obtain ⟨⟨sq,s⟩,hmatch,_⟩ := exactSquares_unique_path a b invI invJ u v r z hA hB x old y hx hy
  refine ⟨sq,hmatch.1,?_,?_⟩
  · exact (congrArg (fun y : Bool×G×R×ZLoc => y.1) hmatch.2.1).trans hyb
  · have hq := hmatch.2.2
    fin_cases s
    · exact Or.inl (by simpa only [qCorner,ite_true] using hq)
    · exact Or.inr (by simpa [qCorner] using hq)

theorem supported_z_orientation_occurs
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (y : Bool×G×R×ZLoc) (old : Face G I J) (xb : Bool)
    (hy : zEntry a b invI invJ r z y old=1) :
    let C := exactSquares a b invI invJ u v r z hA hB
    ∃ sq : SquareID a b invI invJ u v r z,
      (C.x sq).1=xb ∧ C.z sq=y ∧ (C.q0 sq=old ∨ C.q1 sq=old) := by
  have hex : ∃ x : Bool×G×U×V,
      x.1=xb ∧ xEntry a b invI invJ u v x old=1 := by
    cases xb
    · obtain ⟨ui,hui⟩ := hu old.2.1
      obtain ⟨vi,hvi⟩ := hv old.2.2
      exact ⟨(false,old.1,ui,vi),rfl,by simp [xEntry,x00,hui,hvi]⟩
    · obtain ⟨ui,hui⟩ := hu (invI old.2.1)
      obtain ⟨vi,hvi⟩ := hv (invJ old.2.2)
      exact ⟨(true,a old.2.1*old.1*b old.2.2,ui,vi),rfl,by simp [xEntry,x11,hui,hvi]⟩
  obtain ⟨x,hxb,hx⟩ := hex
  obtain ⟨⟨sq,s⟩,hmatch,_⟩ := exactSquares_unique_path a b invI invJ u v r z hA hB x old y hx hy
  refine ⟨sq,?_,hmatch.2.1,?_⟩
  · exact (congrArg (fun x : Bool×G×U×V => x.1) hmatch.1).trans hxb
  · have hq := hmatch.2.2
    fin_cases s
    · exact Or.inl (by simpa only [qCorner,ite_true] using hq)
    · exact Or.inr (by simpa [qCorner] using hq)

end FractionalDimension.TannerSubdivision

#print axioms FractionalDimension.TannerSubdivision.supported_x_orientation_occurs
#print axioms FractionalDimension.TannerSubdivision.supported_z_orientation_occurs