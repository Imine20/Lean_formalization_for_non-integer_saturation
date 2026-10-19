import FractionalDimension.TannerLinkGraph
import FractionalDimension.TannerFullSupport

namespace FractionalDimension.TannerLink
open TannerSeed TannerSubdivisionFibers TannerSubdivision Subdivision LocalCodes

variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Weighted overlap on the full original endpoint-and-occurrence edge ID. -/
def fiberWeight (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (x : Bool × G × U × V) (y : Bool × G × R × Z)
    (e : Sum (G × I) (G × J)) : F2 :=
  ∑ f, if fullSharedEdgeTag x y f = e then
    w f * xEntry a b invI invJ u v x f * zEntry a b invI invJ r z y f else 0

 theorem x00_column
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ui : U) (vi : V)
    (hf : ∀ y e, fiberWeight a b invI invJ u v r z w (false,h,ui,vi) y e = 0)
    (hr : RowsFullSupport r) (i : I) (hi : u ui i = 1) (zi : Z) :
    (∑ j, (w (h,i,j) * v vi j) * z zi j) = 0 := by
  obtain ⟨ri, hri⟩ := hr (invI i)
  have hh := hf (false,a i*h,ri,zi) (Sum.inl (h,i))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.false_eq_true, ↓reduceIte, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumI] at hh
  simpa [xEntry, zEntry, x00, z10, hi, hri, mul_ite, ite_mul] using hh

omit [Fintype G] [DecidableEq G] in
theorem corner_eq_iff (h a b g : G) : h = a * g * b ↔ g = a⁻¹ * h * b⁻¹ := by
  constructor
  · intro he; rw [he]; group
  · rintro rfl; group

omit [Fintype G] [DecidableEq G] in
theorem left_eq_iff (h a g : G) : h = a * g ↔ g = a⁻¹ * h := by
  simpa using (corner_eq_iff h a 1 g)

omit [Fintype G] [DecidableEq G] in
theorem right_eq_iff (h b g : G) : h = g * b ↔ g = h * b⁻¹ := by
  simpa using (corner_eq_iff h 1 b g)

theorem x00_row
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ui : U) (vi : V)
    (hf : ∀ y e, fiberWeight a b invI invJ u v r z w (false,h,ui,vi) y e = 0)
    (hfull : RowsFullSupport z) (j : J) (hi : v vi j = 1) (ri : R) :
    (∑ i, (w (h,i,j) * u ui i) * r ri i) = 0 := by
  obtain ⟨zi, hrow⟩ := hfull (invJ j)
  have hh := hf (true,h*b j,ri,zi) (Sum.inr (h,j))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.false_eq_true, ↓reduceIte, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumJ] at hh
  simpa [xEntry, zEntry, x00, x11, z10, z01, hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem x11_column
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ui : U) (vi : V)
    (hf : ∀ y e, fiberWeight a b invI invJ u v r z w (true,h,ui,vi) y e = 0)
    (hfull : RowsFullSupport r) (i : I) (hi : u ui (invI i) = 1) (zi : Z) :
    (∑ j, (w ((a i)⁻¹*h*(b j)⁻¹,i,j) * v vi (invJ j)) * z zi (invJ j)) = 0 := by
  obtain ⟨ri, hrow⟩ := hfull (i)
  have hh := hf (true,(a i)⁻¹*h,ri,zi) (Sum.inl ((a i)⁻¹*h,i))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    ↓reduceIte, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumI] at hh
  have heq (j : J) (g : G) : h = a i * g * b j ↔ g = (a i)⁻¹ * h * (b j)⁻¹ := corner_eq_iff _ _ _ _
  simp only [xEntry, zEntry, ↓reduceIte, x11, z01] at hh
  simp only [heq] at hh
  simpa [hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem x11_row
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ui : U) (vi : V)
    (hf : ∀ y e, fiberWeight a b invI invJ u v r z w (true,h,ui,vi) y e = 0)
    (hfull : RowsFullSupport z) (j : J) (hi : v vi (invJ j) = 1) (ri : R) :
    (∑ i, (w ((a i)⁻¹*h*(b j)⁻¹,i,j) * u ui (invI i)) * r ri (invI i)) = 0 := by
  obtain ⟨zi, hrow⟩ := hfull (j)
  have hh := hf (false,h*(b j)⁻¹,ri,zi) (Sum.inr (h*(b j)⁻¹,j))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.true_eq_false, ↓reduceIte, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumJ] at hh
  have heq (i : I) (g : G) : h = a i * g * b j ↔ g = (a i)⁻¹ * h * (b j)⁻¹ := corner_eq_iff _ _ _ _
  simp only [xEntry, zEntry, Bool.false_eq_true, ↓reduceIte, x11, z10] at hh
  simp only [heq] at hh
  simpa [hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem z10_column
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ri : R) (zi : Z)
    (hf : ∀ x e, fiberWeight a b invI invJ u v r z w x (false,h,ri,zi) e = 0)
    (hfull : RowsFullSupport u) (i : I) (hi : r ri (invI i) = 1) (vi : V) :
    (∑ j, (w ((a i)⁻¹*h,i,j) * z zi j) * v vi j) = 0 := by
  obtain ⟨ui, hrow⟩ := hfull (i)
  have hh := hf (false,(a i)⁻¹*h,ui,vi) (Sum.inl ((a i)⁻¹*h,i))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.false_eq_true, ↓reduceIte, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumI] at hh
  simpa [xEntry, zEntry, x00, x11, z10, z01, hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem z10_row
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ri : R) (zi : Z)
    (hf : ∀ x e, fiberWeight a b invI invJ u v r z w x (false,h,ri,zi) e = 0)
    (hfull : RowsFullSupport v) (j : J) (hi : z zi j = 1) (ui : U) :
    (∑ i, (w ((a i)⁻¹*h,i,j) * r ri (invI i)) * u ui (invI i)) = 0 := by
  obtain ⟨vi, hrow⟩ := hfull (invJ j)
  have hh := hf (true,h*b j,ui,vi) (Sum.inr (h,j))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.true_eq_false, ↓reduceIte, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumJ] at hh
  have heq (i : I) (g : G) : h * b j = a i * g * b j ↔ g = (a i)⁻¹ * h := by rw [mul_right_cancel_iff]; exact left_eq_iff _ _ _
  simp only [xEntry, zEntry, Bool.false_eq_true, ↓reduceIte, x11, z10] at hh
  simp only [heq] at hh
  simpa [hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem z01_column
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ri : R) (zi : Z)
    (hf : ∀ x e, fiberWeight a b invI invJ u v r z w x (true,h,ri,zi) e = 0)
    (hfull : RowsFullSupport u) (i : I) (hi : r ri i = 1) (vi : V) :
    (∑ j, (w (h*(b j)⁻¹,i,j) * z zi (invJ j)) * v vi (invJ j)) = 0 := by
  obtain ⟨ui, hrow⟩ := hfull (invI i)
  have hh := hf (true,a i*h,ui,vi) (Sum.inl (h,i))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    ↓reduceIte, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumI] at hh
  have heq (j : J) (g : G) : a i * h = a i * g * b j ↔ g = h * (b j)⁻¹ := by rw [mul_assoc, mul_left_cancel_iff]; exact right_eq_iff _ _ _
  simp only [xEntry, zEntry, ↓reduceIte, x11, z01] at hh
  simp only [heq] at hh
  simpa [hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

theorem z01_row
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (w : Face G I J → F2) (h : G) (ri : R) (zi : Z)
    (hf : ∀ x e, fiberWeight a b invI invJ u v r z w x (true,h,ri,zi) e = 0)
    (hfull : RowsFullSupport v) (j : J) (hi : z zi (invJ j) = 1) (ui : U) :
    (∑ i, (w (h*(b j)⁻¹,i,j) * r ri i) * u ui i) = 0 := by
  obtain ⟨vi, hrow⟩ := hfull (j)
  have hh := hf (false,h*(b j)⁻¹,ui,vi) (Sum.inr (h*(b j)⁻¹,j))
  simp only [fiberWeight, fullSharedEdgeTag, edgeEndpoint, sharedEdgeTag,
    Bool.false_eq_true, ↓reduceIte, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq,
    true_and] at hh
  rw [face_fiber_sumJ] at hh
  simpa [xEntry, zEntry, x00, x11, z10, z01, hi, hrow, mul_ite, ite_mul, mul_assoc, mul_comm, mul_left_comm] using hh

end FractionalDimension.TannerLink
