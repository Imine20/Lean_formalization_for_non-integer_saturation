import FractionalDimension.GKActual
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {I J U V : Type*} [Fintype I] [Fintype J]

/-- Testing a supplied spanning row family is equivalent to testing all local
codewords; arbitrary redundant or repeated local rows are allowed. -/
theorem localDot_spans (u : U → I → F2) (v : V → J → F2) (z : I → J → F2)
    (h : ∀ ui vi, localDot (fun i j => u ui i * v vi j) z = 0)
    (x : I → F2) (hx : x ∈ Submodule.span F2 (Set.range u))
    (y : J → F2) (hy : y ∈ Submodule.span F2 (Set.range v)) :
    localDot (fun i j => x i * y j) z = 0 := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨ui,rfl⟩ := hx
    obtain ⟨vi,rfl⟩ := hy
    exact h ui vi
  | zero_left y hy => simp [localDot]
  | zero_right x hx => simp [localDot]
  | add_left x y t hx hy ht ihx ihy =>
    simpa [localDot, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) ihx ihy
  | add_right x y t hx hy ht ihy iht =>
    simpa [localDot, mul_add, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) ihy iht
  | smul_left a x y hx hy ih =>
    simpa [localDot, mul_assoc, ← Finset.mul_sum] using congrArg (a * ·) ih
  | smul_right a x y hx hy ih =>
    simp only [Pi.smul_apply, smul_eq_mul]
    have he : (fun i j => x i * (a * y j)) = fun i j => a * (x i * y j) := by
      funext i j
      ring
    rw [he]
    simpa [localDot, mul_assoc, ← Finset.mul_sum] using congrArg (a * ·) ih
end
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Bridge for the uploaded general row-family code, not just the all-codewords
presentation. The hypotheses say exactly which subspaces its Z rows span. -/
theorem seed_pureX_local_sum_of_spanning
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (w : Face G I J → F2)
    (hw : (faceVector w,0) ∈ (code a b invI invJ u v r z hA hB).centralizer) :
    (∀ h, view10 a invI w h ∈ colSpace CA ⊔ rowSpace CB) ∧
    (∀ h, view01 b invJ w h ∈ colSpace CA ⊔ rowSpace CB) := by
  obtain ⟨h10,h01⟩ := (seed_pureX_centralizer_iff a b invI invJ u v r z hA hB w).mp hw
  constructor
  · intro h
    rw [mem_sum_iff_dual_products]
    intro x hx y hy
    rw [← hr] at hx
    rw [← hz] at hy
    exact localDot_spans r z _ (h10 h) x hx y hy
  · intro h
    rw [mem_sum_iff_dual_products]
    intro x hx y hy
    rw [← hr] at hx
    rw [← hz] at hy
    exact localDot_spans r z _ (h01 h) x hx y hy

/-- Dual sector of the same bridge for arbitrary uploaded local row families. -/
theorem seed_pureZ_local_sum_of_spanning
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (w : Face G I J → F2)
    (hw : (0,faceVector w) ∈ (code a b invI invJ u v r z hA hB).centralizer) :
    (∀ h, view00 w h ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB)) ∧
    (∀ h, view11 a b invI invJ w h ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB)) := by
  obtain ⟨h00,h11⟩ := (seed_pureZ_centralizer_iff a b invI invJ u v r z hA hB w).mp hw
  have he (x : I → J → F2) :
      x ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB) ↔
      ∀ s ∈ CA, ∀ t ∈ CB, localDot (fun i j => s i * t j) x = 0 := by
    simpa only [binaryDual_involutive] using mem_sum_iff_dual_products (binaryDual CA) (binaryDual CB) x
  constructor
  · intro h
    rw [he]
    intro x hx y hy
    rw [← hu] at hx
    rw [← hv] at hy
    exact localDot_spans u v _ (h00 h) x hx y hy
  · intro h
    rw [he]
    intro x hx y hy
    rw [← hu] at hx
    rw [← hv] at hy
    exact localDot_spans u v _ (h11 h) x hx y hy
end
end FractionalDimension.GKDistance
