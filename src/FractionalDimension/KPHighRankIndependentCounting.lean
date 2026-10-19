import FractionalDimension.KPHighRankIndependentProjection

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]
noncomputable local instance {T : Type*} : DecidableEq (Submodule F2 (T → F2)) := Classical.decEq _

@[simp] theorem product_card {α β : Type*} (A : Finset α) (B : Finset β) :
    (A.product B).card = A.card * B.card := Finset.card_product A B

/-- The independent uniform ensemble is the Cartesian product of actual subspaces. -/
noncomputable def pairEnsemble (u v : ℕ) :
    Finset (Submodule F2 (I → F2) × Submodule F2 (J → F2)) := by
  classical
  exact (subspacesWithin (⊤ : Submodule F2 (I → F2)) u).product
    (subspacesWithin (⊤ : Submodule F2 (J → F2)) v)

/-- The fixed-matrix event uses membership in the genuine sum code. -/
noncomputable def matrixPairs (u v : ℕ) (M : I → J → F2) := by
  classical
  exact (pairEnsemble (I := I) (J := J) u v).filter
    (fun p => M ∈ colSpace p.1 ⊔ rowSpace p.2)

noncomputable def codeProjection (CA : Submodule F2 (I → F2)) :
    (I → F2) →ₗ[F2] (I → F2) := Classical.choose (exists_projection_kernel CA)

theorem codeProjection_ker (CA : Submodule F2 (I → F2)) :
    LinearMap.ker (codeProjection CA) = CA := Classical.choose_spec (exists_projection_kernel CA)

/-- For every fixed first code, the second-code fiber is controlled by
containment of a subspace computed from that first code and the actual matrix. -/
theorem matrix_fiber_containment (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (M : I → J → F2)
    (hM : M ∈ colSpace CA ⊔ rowSpace CB) :
    rowSpan (projectColumns (codeProjection CA) M) ≤ CB :=
  projected_rowSpan_le CA CB (codeProjection CA) (by rw [codeProjection_ker]) M hM

/-- Exact finite union cover, before any probability estimate. -/
theorem matrixPairs_cover (u v k l : ℕ) (M : I → J → F2)
    (hkl : k+l ≤ Matrix.rank M+1) :
    matrixPairs u v M ⊆
      ((intersectionCodes (columnSpan M) u k).product
        (subspacesWithin (⊤ : Submodule F2 (J → F2)) v)) ∪
      ((subspacesWithin (⊤ : Submodule F2 (I → F2)) u).biUnion fun CA =>
        if l ≤ Module.finrank F2 (rowSpan (projectColumns (codeProjection CA) M)) then
          ({CA} : Finset _).product (containingCodes
            (rowSpan (projectColumns (codeProjection CA) M)) v)
        else ∅) := by
  classical
  intro p hp
  have hm := Finset.mem_filter.mp hp
  have he := Finset.mem_product.mp hm.1
  by_cases hi : k ≤ Module.finrank F2 (p.1 ⊓ columnSpan M : Submodule F2 (I → F2))
  · apply Finset.mem_union_left
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he.1, hi⟩, he.2⟩
  · have hr := projected_rank_add_intersection p.1 (codeProjection p.1) (codeProjection_ker p.1) M
    rw [rank_eq_rowSpan] at hr
    have hl : l ≤ Module.finrank F2 (rowSpan (projectColumns (codeProjection p.1) M)) := by omega
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨p.1, he.1, ?_⟩
    rw [if_pos hl]
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_filter.mpr ⟨he.2, matrix_fiber_containment p.1 p.2 M hm.2⟩⟩

/-- Uniform fixed-matrix bound with all denominators cleared. The first term
is the Gaussian intersection event; the second is a sum of containment fibers. -/
theorem matrixPairs_scaled_le (u v k l E : ℕ) (M : I → J → F2)
    (hu : u ≤ Fintype.card I) (hv : v ≤ Fintype.card J)
    (hk : k ≤ Matrix.rank M) (hkl : k+l ≤ Matrix.rank M+1)
    (hE₁ : E + (Matrix.rank M-k+1)*k ≤ k*(Fintype.card I-u))
    (hE₂ : E ≤ l*(Fintype.card J-v)) :
    (matrixPairs u v M).card * 2^E ≤ 2 * (pairEnsemble (I := I) (J := J) u v).card := by
  classical
  let A := subspacesWithin (⊤ : Submodule F2 (I → F2)) u
  let B := subspacesWithin (⊤ : Submodule F2 (J → F2)) v
  let X := intersectionCodes (columnSpan M) u k
  let Y := A.biUnion fun CA =>
    if l ≤ Module.finrank F2 (rowSpan (projectColumns (codeProjection CA) M)) then
      ({CA} : Finset _).product (containingCodes (rowSpan (projectColumns (codeProjection CA) M)) v)
    else ∅
  have hX : X.card * 2^E ≤ A.card := by
    have h := intersectionCodes_scaled_le (columnSpan M) u k hu
    have hg := subspacesWithin_card_le (columnSpan M) k (by rwa [← rank_eq_columnSpan])
    have hh : X.card * 2^E * 2^((Matrix.rank M-k+1)*k) ≤
        A.card * 2^((Matrix.rank M-k+1)*k) := by
      calc
        _ = X.card * 2^(E+(Matrix.rank M-k+1)*k) := by rw [pow_add]; ring
        _ ≤ X.card * 2^(k*(Fintype.card I-u)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hE₁)
        _ ≤ (subspacesWithin (columnSpan M) k).card * A.card := h
        _ ≤ 2^((Matrix.rank M-k+1)*k) * A.card := by
          apply Nat.mul_le_mul_right
          simpa [← rank_eq_columnSpan] using hg
        _ = _ := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hh (by positivity)
  have hY : Y.card * 2^E ≤ A.card * B.card := by
    calc
      _ ≤ (∑ CA ∈ A, (if l ≤ Module.finrank F2 (rowSpan (projectColumns (codeProjection CA) M)) then
          ({CA} : Finset _).product (containingCodes (rowSpan (projectColumns (codeProjection CA) M)) v)
          else ∅).card) * 2^E := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ CA ∈ A, (if l ≤ Module.finrank F2 (rowSpan (projectColumns (codeProjection CA) M)) then
          ({CA} : Finset _).product (containingCodes (rowSpan (projectColumns (codeProjection CA) M)) v)
          else ∅).card * 2^E := Finset.sum_mul _ _ _
      _ ≤ ∑ _CA ∈ A, B.card := by
        apply Finset.sum_le_sum
        intro CA hCA
        split_ifs with hl
        · simp only [product_card, Finset.card_singleton, one_mul]
          apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hE₂.trans (Nat.mul_le_mul_right _ hl)))).trans
          exact containingCodes_scaled_le _ v hv
        · simp
      _ = A.card * B.card := by simp
  have hc : (matrixPairs u v M).card ≤ X.card * B.card + Y.card := by
    have hh := (Finset.card_le_card (matrixPairs_cover u v k l M hkl)).trans
      (Finset.card_union_le _ _)
    change (matrixPairs u v M).card ≤ (X.product B).card + Y.card at hh
    rw [show (X.product B).card = X.card*B.card from product_card X B] at hh
    exact hh
  have hh := (Nat.mul_le_mul_right (2^E) hc).trans
    (by nlinarith [Nat.mul_le_mul_right B.card hX] :
      (X.card * B.card + Y.card) * 2^E ≤ 2 * (A.card * B.card))
  simpa [pairEnsemble, A, B] using hh

end FractionalDimension.KPHighRankIndependent
