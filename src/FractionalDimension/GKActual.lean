import FractionalDimension.GKTensor
import FractionalDimension.GKSeed
import FractionalDimension.GKMixing
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The local pure-X kernel is the sum code for the primal pair. -/
theorem mem_sum_iff_dual_products (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (x : I → J → F2) :
    x ∈ colSpace CA ⊔ rowSpace CB ↔
      ∀ u ∈ binaryDual CA, ∀ v ∈ binaryDual CB,
        localDot (fun i j => u i * v j) x = 0 := by
  have he := mem_gridDual_tensor_iff (binaryDual CA) (binaryDual CB) x
  rwa [gridDual_tensor, binaryDual_involutive, binaryDual_involutive] at he
end
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The uploaded code, with local row families enumerating the entire given
binary subspaces and their actual dot-product duals. -/
noncomputable def subspaceSeed (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2)) :
    BinaryStabilizer (Fintype.card (Face G I J)) :=
  code a b invI invJ (fun u : CA => u.val) (fun v : CB => v.val)
    (fun r : binaryDual CA => r.val) (fun z : binaryDual CB => z.val)
    (fun u r => r.property u.val u.property)
    (fun v z => z.property v.val v.property)

/-- Exact bridge to the genuine local sum code, with no distance in its premises. -/
theorem actual_pureX_local_iff (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (w : Face G I J → F2) :
    (faceVector w, 0) ∈ (subspaceSeed a b invI invJ CA CB).centralizer ↔
      (∀ h, view10 a invI w h ∈ colSpace CA ⊔ rowSpace CB) ∧
      (∀ h, view01 b invJ w h ∈ colSpace CA ⊔ rowSpace CB) := by
  unfold subspaceSeed
  rw [seed_pureX_centralizer_iff]
  constructor
  · rintro ⟨h10,h01⟩
    constructor
    · intro h
      rw [mem_sum_iff_dual_products]
      intro r hr z hz
      exact h10 h ⟨r,hr⟩ ⟨z,hz⟩
    · intro h
      rw [mem_sum_iff_dual_products]
      intro r hr z hz
      exact h01 h ⟨r,hr⟩ ⟨z,hz⟩
  · rintro ⟨h10,h01⟩
    constructor
    · intro h r z
      exact (mem_sum_iff_dual_products CA CB _).mp (h10 h) r.val r.property z.val z.property
    · intro h r z
      exact (mem_sum_iff_dual_products CA CB _).mp (h01 h) r.val r.property z.val z.property

/-- The pure-Z kernel uses the dual-pair sum code. -/
theorem actual_pureZ_local_iff (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (w : Face G I J → F2) :
    (0,faceVector w) ∈ (subspaceSeed a b invI invJ CA CB).centralizer ↔
      (∀ h, view00 w h ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB)) ∧
      (∀ h, view11 a b invI invJ w h ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB)) := by
  unfold subspaceSeed
  rw [seed_pureZ_centralizer_iff]
  have he (x : I → J → F2) :
      x ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB) ↔
      ∀ u ∈ CA, ∀ v ∈ CB, localDot (fun i j => u i * v j) x = 0 := by
    simpa only [binaryDual_involutive] using
      mem_sum_iff_dual_products (binaryDual CA) (binaryDual CB) x
  constructor
  · rintro ⟨h00,h11⟩
    constructor
    · intro h
      rw [he]
      intro u hu v hv
      exact h00 h ⟨u,hu⟩ ⟨v,hv⟩
    · intro h
      rw [he]
      intro u hu v hv
      exact h11 h ⟨u,hu⟩ ⟨v,hv⟩
  · rintro ⟨h00,h11⟩
    constructor
    · intro h u v
      exact (he _).mp (h00 h) u.val u.property v.val v.property
    · intro h u v
      exact (he _).mp (h11 h) u.val u.property v.val v.property

/-- An actual seed centralizer has robust minimum decompositions in every
10-corner local view; the existence is proved from the honest input. -/
theorem actual_pureX_local_decomposition (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (w : Face G I J → F2)
    (hw : (faceVector w, 0) ∈ (subspaceSeed a b invI invJ CA CB).centralizer) (h : G) :
    ∃ c r, MinimalDecomposition CA CB (view10 a invI w h) c r ∧
      rho * Delta * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight (view10 a invI w h) := by
  have hm := ((actual_pureX_local_iff a b invI invJ CA CB w).mp hw).1 h
  obtain ⟨c,r,hcr⟩ := exists_minimal_decomposition CA CB _ hm
  exact ⟨c,r,hcr,minimal_decomposition_robust H.primal
    (mul_nonneg H.rho_pos.le (Nat.cast_nonneg Delta)) _ _ _ hcr⟩
end
end FractionalDimension.GKDistance
