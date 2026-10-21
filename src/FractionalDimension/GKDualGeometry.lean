import FractionalDimension.GKDualLocal
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]
def dualFace (a : I → G) : Face G I J ≃ Face G I J where
  toFun f := (a f.2.1 * f.1, f.2.1, f.2.2)
  invFun f := ((a f.2.1)⁻¹ * f.1, f.2.1, f.2.2)
  left_inv f := by ext <;> simp [mul_assoc]
  right_inv f := by ext <;> simp [mul_assoc]
@[simp] theorem dualFace_coordinate (a : I → G) (g : G) (i : I) (j : J) :
    dualFace a (g,i,j) = (a i*g,i,j) := rfl

theorem dual_x00 (a : I → G) (p : I ≃ I) (h : G) (r : I → F2) (z : J → F2) :
    (fun f => x00 h (fun i => r (p i)) z (dualFace a f)) = z10 a p h r z := by
  funext f; rfl

theorem dual_x11 (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i) (h : G) (r : I → F2) (z : J → F2) :
    (fun f => x11 (fun i => (a i)⁻¹) b p q h (fun i => r (p i)) z (dualFace a f)) =
      z01 b q h r z := by
  funext f
  simp [x11,z01,dualFace,hp,mul_assoc]

theorem dual_z10 (a : I → G) (p : I ≃ I) (hp : ∀ i, p (p i) = i)
    (h : G) (u : I → F2) (v : J → F2) :
    (fun f => z10 (fun i => (a i)⁻¹) p h (fun i => u (p i)) v (dualFace a f)) =
      x00 h u v := by
  funext f
  simp [z10,x00,dualFace,hp,mul_assoc]

theorem dual_z01 (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (h : G) (u : I → F2) (v : J → F2) :
    (fun f => z01 b q h (fun i => u (p i)) v (dualFace a f)) = x11 a b p q h u v := by
  funext f; rfl

noncomputable def dualFin (a : I → G) : Fin (Fintype.card (Face G I J)) ≃
    Fin (Fintype.card (Face G I J)) :=
  (Fintype.equivFin (Face G I J)).symm.trans ((dualFace a).trans (Fintype.equivFin _))

noncomputable def dualPauli (a : I → G) : Pauli (Fintype.card (Face G I J)) ≃ₗ[F2]
    Pauli (Fintype.card (Face G I J)) where
  toFun x := (fun k => x.2 ((dualFin a).symm k), fun k => x.1 ((dualFin a).symm k))
  invFun x := (fun k => x.2 (dualFin a k), fun k => x.1 (dualFin a k))
  left_inv x := by ext k <;> simp
  right_inv x := by ext k <;> simp
  map_add' x y := rfl
  map_smul' c x := rfl

theorem dualPauli_symplectic (a : I → G) (x y : Pauli (Fintype.card (Face G I J))) :
    symplectic (dualPauli a x) (dualPauli a y) = -symplectic x y := by
  change (∑ k, (x.2 ((dualFin a).symm k) * y.1 ((dualFin a).symm k) -
    x.1 ((dualFin a).symm k) * y.2 ((dualFin a).symm k))) = _
  rw [(dualFin a).symm.sum_comp (fun k => x.2 k * y.1 k - x.1 k * y.2 k)]
  simp only [symplectic, ← Finset.sum_neg_distrib, neg_sub]

theorem dualPauli_face (a : I → G) (x z : Face G I J → F2) :
    dualPauli a (faceVector x,faceVector z) =
      (faceVector (z ∘ (dualFace a).symm),faceVector (x ∘ (dualFace a).symm)) := by
  ext k <;> simp [dualPauli,dualFin,faceVector]

theorem dualPauli_weight (a : I → G) (x : Pauli (Fintype.card (Face G I J))) :
    pauliWeight (dualPauli a x) = pauliWeight x := by
  classical
  unfold pauliWeight
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [nonidentityAt]
  convert (dualFin a).symm.sum_comp (fun k => if x.1 k ≠ 0 ∨ x.2 k ≠ 0 then (1 : ℕ) else 0) using 1 <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> simp [dualPauli, or_comm] <;> split_ifs <;> simp_all
end
end FractionalDimension.GKDistance
