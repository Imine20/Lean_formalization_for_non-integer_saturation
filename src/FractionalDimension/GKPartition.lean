import FractionalDimension.GKSpanning
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed

section Weight
variable {K L : Type*} [Fintype K] [Fintype L]
theorem weight_comp_equiv (e : K ≃ L) (w : L → F2) : weight (fun k => w (e k)) = weight w := by
  classical
  unfold weight
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  convert Equiv.sum_comp e (fun l => if w l ≠ 0 then (1 : ℕ) else 0) using 1 <;>
    apply Finset.sum_congr rfl <;> intro k hk <;> split_ifs <;> rfl
end Weight

section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Each corner type partitions the labelled face coordinates exactly once. -/
def corner10Equiv (a : I → G) (invI : I ≃ I) : Face G I J ≃ Face G I J where
  toFun f := (a f.2.1 * f.1, invI f.2.1, f.2.2)
  invFun f := ((a (invI.symm f.2.1))⁻¹ * f.1, invI.symm f.2.1, f.2.2)
  left_inv := by intro f; ext <;> simp [mul_assoc]
  right_inv := by intro f; ext <;> simp [mul_assoc]

def corner01Equiv (b : J → G) (invJ : J ≃ J) : Face G I J ≃ Face G I J where
  toFun f := (f.1 * b f.2.2, f.2.1, invJ f.2.2)
  invFun f := (f.1 * (b (invJ.symm f.2.2))⁻¹, f.2.1, invJ.symm f.2.2)
  left_inv := by intro f; ext <;> simp [mul_assoc]
  right_inv := by intro f; ext <;> simp [mul_assoc]

def corner11Equiv (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J) :
    Face G I J ≃ Face G I J where
  toFun f := (a f.2.1 * f.1 * b f.2.2, invI f.2.1, invJ f.2.2)
  invFun f := ((a (invI.symm f.2.1))⁻¹ * f.1 * (b (invJ.symm f.2.2))⁻¹,
    invI.symm f.2.1, invJ.symm f.2.2)
  left_inv := by intro f; ext <;> simp [mul_assoc]
  right_inv := by intro f; ext <;> simp [mul_assoc]

/-- Exact disjoint-support weight sum, with no graph simplicity assumption. -/
theorem weight_eq_sum_view00 (w : Face G I J → F2) :
    weight w = ∑ h : G, gridWeight (view00 w h) := by
  classical
  simp only [gridWeight, weight, view00, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem weight_eq_sum_view10 (a : I → G) (invI : I ≃ I) (w : Face G I J → F2) :
    weight w = ∑ h : G, gridWeight (view10 a invI w h) := by
  rw [← weight_comp_equiv (corner10Equiv (J := J) a invI).symm w, weight_eq_sum_view00]
  rfl

theorem weight_eq_sum_view01 (b : J → G) (invJ : J ≃ J) (w : Face G I J → F2) :
    weight w = ∑ h : G, gridWeight (view01 b invJ w h) := by
  rw [← weight_comp_equiv (corner01Equiv (I := I) b invJ).symm w, weight_eq_sum_view00]
  rfl

theorem weight_eq_sum_view11 (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (w : Face G I J → F2) :
    weight w = ∑ h : G, gridWeight (view11 a b invI invJ w h) := by
  rw [← weight_comp_equiv (corner11Equiv a b invI invJ).symm w, weight_eq_sum_view00]
  rfl

/-- The binary face weight is the ordinary Pauli weight in a pure sector. -/
theorem pureX_face_weight (w : Face G I J → F2) :
    pauliWeight (faceVector w,0) = weight w := by
  have h := weight_comp_equiv (Fintype.equivFin (Face G I J)).symm w
  calc
    _ = weight (faceVector w) := by
      classical
      unfold pauliWeight weight
      congr 1
      ext q
      simp [nonidentityAt]
    _ = weight w := h

theorem pureZ_face_weight (w : Face G I J → F2) :
    pauliWeight (0,faceVector w) = weight w := by
  have h := weight_comp_equiv (Fintype.equivFin (Face G I J)).symm w
  calc
    _ = weight (faceVector w) := by
      classical
      unfold pauliWeight weight
      congr 1
      ext q
      simp [nonidentityAt]
    _ = weight w := h

/-- Weight versus the two minimal local line norms, the numerical step in LZ
Theorem 9. The missing global lower bound on these norms is not assumed here. -/
theorem weight_controls_two_norms (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta : ℝ) (H : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (w : Face G I J → F2) (c10 r10 c01 r01 : G → I → J → F2)
    (h10 : ∀ h, MinimalDecomposition CA CB (view10 a invI w h) (c10 h) (r10 h))
    (h01 : ∀ h, MinimalDecomposition CA CB (view01 b invJ w h) (c01 h) (r01 h)) :
    rho * Delta / 2 *
      ((∑ h, (nonzeroCols (c10 h) + nonzeroRows (r10 h) : ℕ)) +
       (∑ h, (nonzeroCols (c01 h) + nonzeroRows (r01 h) : ℕ)) : ℕ) ≤ (weight w : ℝ) := by
  have hA := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => minimal_decomposition_robust H hpos _ _ _ (h10 h))
  have hB := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => minimal_decomposition_robust H hpos _ _ _ (h01 h))
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← weight_eq_sum_view10 a invI w] at hA
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← weight_eq_sum_view01 b invJ w] at hB
  push_cast at hA hB ⊢
  linarith
end
end FractionalDimension.GKDistance
