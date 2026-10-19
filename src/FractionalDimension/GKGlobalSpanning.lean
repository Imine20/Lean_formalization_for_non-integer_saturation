import FractionalDimension.GKRepresentations

namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Arbitrary spanning rows generate every actual local tensor patch. -/
theorem global_patchX_spanning
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (corner : Bool) (h : G) (t : I → J → F2) (ht : t ∈ tensorCode CA CB) :
    patchXLinear a b invI invJ corner h t ∈
      (code a b invI invJ u v r z hA hB).stabilizer := by
  let S := (code a b invI invJ u v r z hA hB).stabilizer
  have elementary (x : I → F2) (hx : x ∈ CA) (y : J → F2) (hy : y ∈ CB) :
      patchXLinear a b invI invJ corner h (fun i j => x i * y j) ∈ S := by
    rw [← hu] at hx
    rw [← hv] at hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨ui,rfl⟩ := hx
      obtain ⟨vi,rfl⟩ := hy
      have he : patchXLinear a b invI invJ corner h (fun i j => u ui i * v vi j) =
          generator a b invI invJ u v r z (Sum.inl (corner,h,ui,vi)) := by
        cases corner <;> rfl
      rw [he]
      exact Submodule.subset_span ⟨Sum.inl (corner,h,ui,vi),rfl⟩
    | zero_left y hy =>
      simp only [Pi.zero_apply, zero_mul]
      change (patchXLinear a b invI invJ corner h) 0 ∈ S
      rw [map_zero]; exact S.zero_mem
    | zero_right x hx =>
      change (patchXLinear a b invI invJ corner h) 0 ∈ S
      rw [map_zero]; exact S.zero_mem
    | add_left x y t hx hy ht ihx ihy =>
      simp only [Pi.add_apply, add_mul]
      change (patchXLinear a b invI invJ corner h)
        ((fun i j => x i * t j) + (fun i j => y i * t j)) ∈ S
      rw [map_add]; exact S.add_mem ihx ihy
    | add_right x y t hx hy ht ihy iht =>
      simp only [Pi.add_apply, mul_add]
      change (patchXLinear a b invI invJ corner h)
        ((fun i j => x i * y j) + (fun i j => x i * t j)) ∈ S
      rw [map_add]; exact S.add_mem ihy iht
    | smul_left k x y hx hy ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      change (patchXLinear a b invI invJ corner h) (k • (fun i j => x i * y j)) ∈ S
      rw [map_smul]; exact S.smul_mem k ih
    | smul_right k x y hx hy ih =>
      have he : (fun i j => x i * (k • y) j) = k • (fun i j => x i * y j) := by
        funext i j; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [he, map_smul]
      exact S.smul_mem k ih
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x,hx,y,hy,rfl⟩ := ht
    exact elementary x hx y hy
  | zero => simpa using S.zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using S.add_mem ihx ihy
  | smul k x hx ih => simpa only [map_smul] using S.smul_mem k ih

/-- The frozen transfer theorem, now bridged to the actual arbitrary spanning
row presentation. The all-codeword patch and its supplied-row realization are
both retained in the conclusion. -/
theorem global_decomposition_transfer_spanning
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r0 : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r0 ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (corner : Bool) (h : G) (c r c' r' : I → J → F2)
    (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (hc' : c' ∈ colSpace CA) (hr' : r' ∈ rowSpace CB) (he : c+r = c'+r') :
    ∃ t ∈ tensorCode CA CB, c' = c+t ∧ r' = r-t ∧
      patchXLinear a b invI invJ corner h t ∈ (subspaceSeed a b invI invJ CA CB).stabilizer ∧
      patchXLinear a b invI invJ corner h t ∈ (code a b invI invJ u v r0 z hA hB).stabilizer := by
  obtain ⟨t,ht,hc0,hr0,hp⟩ := decomposition_transfer_is_stabilizer a b invI invJ corner h CA CB
    c r c' r' hc hr hc' hr' he
  exact ⟨t,ht,hc0,hr0,hp,global_patchX_spanning a b invI invJ u v r0 z hA hB CA CB hu hv corner h t ht⟩
end
end FractionalDimension.GKDistance
