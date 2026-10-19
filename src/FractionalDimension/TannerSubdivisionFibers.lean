import FractionalDimension.SubdivisionEdgewise
import FractionalDimension.TannerSeed

/-!
# Even overlap on each individual labeled Tanner shared edge

The four corner computations are proved from the same local primal/dual dot
identities as the actual seed. Repeated group values never merge distinct
occurrence indices. These are the parity witnesses consumed by the exact
edgewise sorted-face pairing.
-/

namespace FractionalDimension.TannerSubdivisionFibers

open TannerSeed

variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

omit [Fintype I] in
theorem fiber_x00_z10 (a : I → G) (invI : I ≃ I)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hB : (∑ j : J, v j * z j) = 0) (i : I) :
    (∑ j : J, ∑ g : G, x00 h u v (g, i, j) * z10 a invI k r z (g, i, j)) = 0 := by
  simp only [x00, z10]
  simp_rw [sum_at_group]
  by_cases hc : k = a i * h
  · simp only [hc, ite_true]
    exact sum_tensor_dot (u i) (r (invI i)) v z hB
  · simp [hc]

omit [Fintype J] in
theorem fiber_x00_z01 (b : J → G) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hA : (∑ i : I, u i * r i) = 0) (j : J) :
    (∑ i : I, ∑ g : G, x00 h u v (g, i, j) * z01 b invJ k r z (g, i, j)) = 0 := by
  simp only [x00, z01]
  simp_rw [sum_at_group]
  by_cases hc : k = h * b j
  · simp only [hc, ite_true]
    simpa only [mul_comm] using sum_tensor_dot (v j) (z (invJ j)) u r hA
  · simp [hc]

omit [Fintype J] in
theorem fiber_x11_z10 (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hA : (∑ i : I, u i * r i) = 0) (j : J) :
    (∑ i : I, ∑ g : G,
      x11 a b invI invJ h u v (g, i, j) * z10 a invI k r z (g, i, j)) = 0 := by
  simp only [x11, z10]
  simp_rw [sum_at_corner]
  have hprod (i : I) : a i * (a i)⁻¹ * h * (b j)⁻¹ = h * (b j)⁻¹ := by group
  simp only [← mul_assoc, hprod]
  have hAinv : (∑ i : I, u (invI i) * r (invI i)) = 0 := by
    calc
      _ = ∑ i : I, u i * r i := invI.sum_comp _
      _ = 0 := hA
  by_cases hc : k = h * (b j)⁻¹
  · simp only [hc, ite_true]
    simpa only [mul_comm] using
      sum_tensor_dot (v (invJ j)) (z j)
        (fun i => u (invI i)) (fun i => r (invI i)) hAinv
  · simp [hc]

omit [Fintype I] in
theorem fiber_x11_z01 (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hB : (∑ j : J, v j * z j) = 0) (i : I) :
    (∑ j : J, ∑ g : G,
      x11 a b invI invJ h u v (g, i, j) * z01 b invJ k r z (g, i, j)) = 0 := by
  simp only [x11, z01]
  simp_rw [sum_at_corner]
  have hprod (j : J) : (a i)⁻¹ * h * (b j)⁻¹ * b j = (a i)⁻¹ * h := by group
  simp only [hprod]
  have hBinv : (∑ j : J, v (invJ j) * z (invJ j)) = 0 := by
    calc
      _ = ∑ j : J, v j * z j := invJ.sum_comp _
      _ = 0 := hB
  by_cases hc : k = (a i)⁻¹ * h
  · simp only [hc, ite_true]
    exact sum_tensor_dot (u (invI i)) (r i)
      (fun j => v (invJ j)) (fun j => z (invJ j)) hBinv
  · simp [hc]

omit [Group G] [DecidableEq G] in
theorem face_fiber_sumI [DecidableEq I] (p : Face G I J → F2) (i : I) :
    (∑ f : Face G I J, if f.2.1 = i then p f else 0) =
      ∑ j : J, ∑ g : G, p (g, i, j) := by
  have h := face_dot_eq_overlap (fun f => if f.2.1 = i then p f else 0) (fun _ => 1)
  calc
    _ = ∑ i' : I, ∑ j : J, ∑ g : G, if i' = i then p (g, i', j) else 0 := by
      simpa only [overlap, mul_one] using h
    _ = ∑ i' : I, if i' = i then (∑ j : J, ∑ g : G, p (g, i', j)) else 0 := by
      apply Finset.sum_congr rfl
      intro i' _
      by_cases he : i' = i <;> simp [he]
    _ = _ := by simp

omit [Group G] [DecidableEq G] in
theorem face_fiber_sumJ [DecidableEq J] (p : Face G I J → F2) (j : J) :
    (∑ f : Face G I J, if f.2.2 = j then p f else 0) =
      ∑ i : I, ∑ g : G, p (g, i, j) := by
  have h := face_dot_eq_overlap (fun f => if f.2.2 = j then p f else 0) (fun _ => 1)
  calc
    _ = ∑ i : I, ∑ j' : J, ∑ g : G, if j' = j then p (g, i, j') else 0 := by
      simpa only [overlap, mul_one] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j' : J, if j' = j then (∑ g : G, p (g, i, j')) else 0 := by
          apply Finset.sum_congr rfl
          intro j' _
          by_cases he : j' = j <;> simp [he]
        _ = _ := by simp

variable {U V R ZLoc : Type*}

/-- Equal check-part bits share an A occurrence; opposite bits share a B
occurrence. The check IDs already retain the relevant old group endpoint. -/
def sharedEdgeTag (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (f : Face G I J) : Sum I J :=
  if x.1 = y.1 then Sum.inl f.2.1 else Sum.inr f.2.2

/-- Every individual labeled edge overlap vanishes, with no occurrence merging. -/
theorem shared_edge_dot_zero [DecidableEq I] [DecidableEq J]
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc) (e : Sum I J) :
    (∑ f : Face G I J, if sharedEdgeTag x y f = e then
      xEntry a b invI invJ u v x f * zEntry a b invI invJ r z y f else 0) = 0 := by
  rcases x with ⟨cx, h, ui, vi⟩
  rcases y with ⟨cy, k, ri, zi⟩
  cases cx <;> cases cy <;> cases e
  · simp [sharedEdgeTag, xEntry, zEntry]
    rw [face_fiber_sumI]
    exact fiber_x00_z10 a invI h k (u ui) (r ri) (v vi) (z zi) (hB vi zi) _
  · simp [sharedEdgeTag]
  · simp [sharedEdgeTag]
  · simp [sharedEdgeTag, xEntry, zEntry]
    rw [face_fiber_sumJ]
    exact fiber_x00_z01 b invJ h k (u ui) (r ri) (v vi) (z zi) (hA ui ri) _
  · simp [sharedEdgeTag]
  · simp [sharedEdgeTag, xEntry, zEntry]
    rw [face_fiber_sumJ]
    exact fiber_x11_z10 a b invI invJ h k (u ui) (r ri) (v vi) (z zi) (hA ui ri) _
  · simp [sharedEdgeTag, xEntry, zEntry]
    rw [face_fiber_sumI]
    exact fiber_x11_z01 a b invI invJ h k (u ui) (r ri) (v vi) (z zi) (hB vi zi) _
  · simp [sharedEdgeTag]

/-- The even-cardinality witnesses for the manuscript's actual edgewise lists
are now proved from local primal/dual orthogonality. -/
theorem shared_edge_card_even [DecidableEq I] [DecidableEq J]
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc) (e : Sum I J) :
    Even (Fintype.card (Subdivision.FiberCommon
      (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) sharedEdgeTag x y e)) :=
  Subdivision.fiber_card_even_of_dot_zero _ _ _ x y e
    (shared_edge_dot_zero a b invI invJ u v r z hA hB x y e)

end FractionalDimension.TannerSubdivisionFibers
