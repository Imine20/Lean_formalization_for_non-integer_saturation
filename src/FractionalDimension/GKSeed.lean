import FractionalDimension.GKLocal

namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed

section SeedKernel
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]
variable (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)

omit a b invI invJ u v r z hA hB in
theorem face_pureX_pair (w t : Face G I J → F2) :
    symplectic (faceVector w, 0) (0, faceVector t) = overlap t w := by
  simp only [symplectic, Pi.zero_apply, zero_mul, sub_zero]
  rw [faceVector_dot, face_dot_eq_overlap]
  unfold overlap
  simp [mul_comm]

omit a b invI invJ u v r z hA hB in
theorem face_pureZ_pair (w t : Face G I J → F2) :
    symplectic (0, faceVector w) (faceVector t, 0) = -overlap t w := by
  simp only [symplectic, Pi.zero_apply, zero_mul, zero_sub]
  rw [Finset.sum_neg_distrib]
  rw [faceVector_dot, face_dot_eq_overlap]
  unfold overlap
  simp [mul_comm]

/-- Exact actual-seed pure-X kernel, in the two inverse-labelled Z-corner views. -/
theorem seed_pureX_centralizer_iff (w : Face G I J → F2) :
    (faceVector w, 0) ∈ (code a b invI invJ u v r z hA hB).centralizer ↔
    (∀ h ri zi, localDot (fun i j => r ri i * z zi j) (view10 a invI w h) = 0) ∧
    (∀ h ri zi, localDot (fun i j => r ri i * z zi j) (view01 b invJ w h) = 0) := by
  constructor
  · intro hp
    constructor
    · intro h ri zi
      have hh := hp (generator a b invI invJ u v r z (Sum.inr (false,h,ri,zi)))
        (Submodule.subset_span ⟨Sum.inr (false,h,ri,zi), rfl⟩)
      change symplectic (faceVector w, 0) (0, faceVector (z10 a invI h (r ri) (z zi))) = 0 at hh
      rwa [face_pureX_pair, overlap_z10_view] at hh
    · intro h ri zi
      have hh := hp (generator a b invI invJ u v r z (Sum.inr (true,h,ri,zi)))
        (Submodule.subset_span ⟨Sum.inr (true,h,ri,zi), rfl⟩)
      change symplectic (faceVector w, 0) (0, faceVector (z01 b invJ h (r ri) (z zi))) = 0 at hh
      rwa [face_pureX_pair, overlap_z01_view] at hh
  · rintro ⟨h10,h01⟩ s hs
    change s ∈ Submodule.span F2 (Set.range (generator a b invI invJ u v r z)) at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨idx,rfl⟩ := hs
      cases idx with
      | inl x => simp [generator, symplectic]
      | inr y =>
        rcases y with ⟨c,h,ri,zi⟩
        cases c
        · change symplectic (faceVector w, 0) (0, faceVector (z10 a invI h (r ri) (z zi))) = 0
          rw [face_pureX_pair, overlap_z10_view]
          exact h10 h ri zi
        · change symplectic (faceVector w, 0) (0, faceVector (z01 b invJ h (r ri) (z zi))) = 0
          rw [face_pureX_pair, overlap_z01_view]
          exact h01 h ri zi
    | zero => exact symplectic_zero_right _
    | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
    | smul k s _ hs => rw [symplectic_smul_right, hs, smul_zero]

/-- Exact actual-seed pure-Z kernel in the X-corner views. -/
theorem seed_pureZ_centralizer_iff (w : Face G I J → F2) :
    (0, faceVector w) ∈ (code a b invI invJ u v r z hA hB).centralizer ↔
    (∀ h ui vi, localDot (fun i j => u ui i * v vi j) (view00 w h) = 0) ∧
    (∀ h ui vi, localDot (fun i j => u ui i * v vi j) (view11 a b invI invJ w h) = 0) := by
  constructor
  · intro hp
    constructor
    · intro h ui vi
      have hh := hp (generator a b invI invJ u v r z (Sum.inl (false,h,ui,vi)))
        (Submodule.subset_span ⟨Sum.inl (false,h,ui,vi), rfl⟩)
      change symplectic (0,faceVector w) (faceVector (x00 h (u ui) (v vi)),0) = 0 at hh
      simpa only [face_pureZ_pair, overlap_x00_view, neg_eq_zero] using hh
    · intro h ui vi
      have hh := hp (generator a b invI invJ u v r z (Sum.inl (true,h,ui,vi)))
        (Submodule.subset_span ⟨Sum.inl (true,h,ui,vi), rfl⟩)
      change symplectic (0,faceVector w) (faceVector (x11 a b invI invJ h (u ui) (v vi)),0) = 0 at hh
      simpa only [face_pureZ_pair, overlap_x11_view, neg_eq_zero] using hh
  · rintro ⟨h00,h11⟩ s hs
    change s ∈ Submodule.span F2 (Set.range (generator a b invI invJ u v r z)) at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨idx,rfl⟩ := hs
      cases idx with
      | inr y => simp [generator, symplectic]
      | inl x =>
        rcases x with ⟨c,h,ui,vi⟩
        cases c
        · change symplectic (0,faceVector w) (faceVector (x00 h (u ui) (v vi)),0) = 0
          rw [face_pureZ_pair, overlap_x00_view, h00 h ui vi, neg_zero]
        · change symplectic (0,faceVector w) (faceVector (x11 a b invI invJ h (u ui) (v vi)),0) = 0
          rw [face_pureZ_pair, overlap_x11_view, h11 h ui vi, neg_zero]
    | zero => exact symplectic_zero_right _
    | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
    | smul k s _ hs => rw [symplectic_smul_right, hs, smul_zero]
end SeedKernel
end FractionalDimension.GKDistance
