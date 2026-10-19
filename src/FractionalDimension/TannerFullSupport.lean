import FractionalDimension.LocalFullSupport
import FractionalDimension.TannerSubdivision

namespace FractionalDimension.LocalCodes

def RowsFullSupport {I K : Type*} (g : K→I→F2) : Prop := ∀ i, ∃ k, g k i=1

theorem f2_ne_zero_iff_eq_one (x : F2) : x≠0 ↔ x=1 := by
  constructor
  · intro hx
    apply ZMod.val_injective 2
    have hpos : 0<x.val := ZMod.val_pos.mpr hx
    have hlt := ZMod.val_lt x
    have hv : x.val=1 := by omega
    simpa only [ZMod.val_one_eq_one_mod,show 1%2=1 by rfl] using hv
  · rintro rfl
    exact one_ne_zero

theorem rowsFullSupport_of_span {I K : Type*}
    (C : Submodule F2 (I→F2)) (g : K→I→F2)
    (hspan : Submodule.span F2 (Set.range g)=C) (hfull : FullSupport C) : RowsFullSupport g := by
  intro i
  obtain ⟨k,hk⟩ := exists_row_nonzero_of_span C g hspan hfull i
  exact ⟨k,(f2_ne_zero_iff_eq_one _).mp hk⟩

end FractionalDimension.LocalCodes

namespace FractionalDimension.TannerSeed
open LocalCodes
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

omit [Fintype G] [Fintype I] [Fintype J] in
/-- Every actual old face qubit has an original check at each of its four
left-right corners, derived from the actual local spanning rows' full support. -/
theorem corner_rows_exist
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : Z→J→F2)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (f : Face G I J) :
    (∃ ui vi, xEntry a b invI invJ u v (false,f.1,ui,vi) f=1) ∧
    (∃ ui vi, xEntry a b invI invJ u v (true,a f.2.1*f.1*b f.2.2,ui,vi) f=1) ∧
    (∃ ri zi, zEntry a b invI invJ r z (false,a f.2.1*f.1,ri,zi) f=1) ∧
    (∃ ri zi, zEntry a b invI invJ r z (true,f.1*b f.2.2,ri,zi) f=1) := by
  obtain ⟨ui0,hu0⟩ := hu f.2.1
  obtain ⟨ui1,hu1⟩ := hu (invI f.2.1)
  obtain ⟨vi0,hv0⟩ := hv f.2.2
  obtain ⟨vi1,hv1⟩ := hv (invJ f.2.2)
  obtain ⟨ri0,hr0⟩ := hr f.2.1
  obtain ⟨ri1,hr1⟩ := hr (invI f.2.1)
  obtain ⟨zi0,hz0⟩ := hz f.2.2
  obtain ⟨zi1,hz1⟩ := hz (invJ f.2.2)
  refine ⟨⟨ui0,vi0,?_⟩,⟨ui1,vi1,?_⟩,⟨ri1,zi0,?_⟩,⟨ri0,zi1,?_⟩⟩
  · simp [xEntry,x00,hu0,hv0]
  · simp [xEntry,x11,hu1,hv1]
  · simp [zEntry,z10,hr1,hz0]
  · simp [zEntry,z01,hr0,hz1]

end FractionalDimension.TannerSeed