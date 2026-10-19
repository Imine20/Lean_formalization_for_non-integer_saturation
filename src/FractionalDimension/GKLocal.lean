import FractionalDimension.GKDistance

namespace FractionalDimension.GKDistance
open scoped BigOperators

section Tensor
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Concrete tensor product code, as the span of elementary products. -/
def tensorCode (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2)) :
    Submodule F2 (I → J → F2) :=
  Submodule.span F2 {x | ∃ u ∈ CA, ∃ v ∈ CB, x = fun i j => u i * v j}

/-- The column code really is CA tensor the full space, not a surrogate. -/
theorem colSpace_eq_tensor_full (CA : Submodule F2 (I → F2)) :
    colSpace (J := J) CA = tensorCode CA ⊤ := by
  classical
  apply le_antisymm
  · intro x hx
    have he : x = ∑ j : J, singleCol j (fun i => x i j) := by
      funext i k
      simp [singleCol]
    rw [he]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.subset_span
    refine ⟨fun i => x i j, hx j, fun k => if k = j then 1 else 0, trivial, ?_⟩
    funext i k
    simp [singleCol, mul_ite]
  · apply Submodule.span_le.mpr
    rintro x ⟨u, hu, v, _, rfl⟩ j
    convert CA.smul_mem (v j) hu using 1
    ext i
    simp [mul_comm]

/-- The analogous row code is the full space tensor CB. -/
theorem rowSpace_eq_full_tensor (CB : Submodule F2 (J → F2)) :
    rowSpace (I := I) CB = tensorCode ⊤ CB := by
  classical
  apply le_antisymm
  · intro x hx
    have he : x = ∑ i : I, (fun k j => if k = i then x i j else 0) := by
      funext k j
      simp
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    refine ⟨fun k => if k = i then 1 else 0, trivial, x i, hx i, ?_⟩
    funext k j
    simp [ite_mul]
  · apply Submodule.span_le.mpr
    rintro x ⟨u, _, v, hv, rfl⟩ i
    exact CB.smul_mem (u i) hv

/-- Explicit binary dual used for both primal and dual robust-product inputs. -/
def binaryDual {K : Type*} [Fintype K] (C : Submodule F2 (K → F2)) :
    Submodule F2 (K → F2) where
  carrier := {z | ∀ u ∈ C, (∑ k, u k * z k) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u hu
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx u hu, hy u hu, add_zero]
  smul_mem' := by
    intro a z hz u hu
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ k, u k * (a * z k) = a * (u k * z k) by intro k; ring]
    rw [← Finset.mul_sum, hz u hu, mul_zero]

/-- No distance or correctability assumption occurs in the input record. -/
structure LocalExpansionInputs (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (rho : ℝ) (Delta : ℕ) : Prop where
  cardA : Fintype.card I = Delta
  cardB : Fintype.card J = Delta
  rho_pos : 0 < rho
  degree_pos : 0 < Delta
  primal : ProductExpansion CA CB rho Delta
  dual : ProductExpansion (binaryDual CA) (binaryDual CB) rho Delta

end Tensor

section Corners
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]
open TannerSeed

def view00 (w : Face G I J → F2) (h : G) : I → J → F2 := fun i j => w (h,i,j)
def view11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (w : Face G I J → F2) (h : G) : I → J → F2 :=
  fun i j => w ((a (invI.symm i))⁻¹ * h * (b (invJ.symm j))⁻¹, invI.symm i, invJ.symm j)
def view10 (a : I → G) (invI : I ≃ I)
    (w : Face G I J → F2) (h : G) : I → J → F2 :=
  fun i j => w ((a (invI.symm i))⁻¹ * h, invI.symm i, j)
def view01 (b : J → G) (invJ : J ≃ J)
    (w : Face G I J → F2) (h : G) : I → J → F2 :=
  fun i j => w (h * (b (invJ.symm j))⁻¹, i, invJ.symm j)

def localDot (x y : I → J → F2) : F2 := ∑ i, ∑ j, x i j * y i j

theorem overlap_x00_view (w : Face G I J → F2) (h : G)
    (u : I → F2) (v : J → F2) :
    overlap (x00 h u v) w = localDot (fun i j => u i * v j) (view00 w h) := by
  unfold overlap x00 localDot view00
  simp_rw [sum_at_group]

theorem overlap_x11_view (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (w : Face G I J → F2) (h : G)
    (u : I → F2) (v : J → F2) :
    overlap (x11 a b invI invJ h u v) w =
      localDot (fun i j => u i * v j) (view11 a b invI invJ w h) := by
  unfold overlap x11 localDot view11
  simp_rw [sum_at_corner]
  conv_rhs => rw [← invI.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← invJ.sum_comp]
  simp

theorem overlap_z10_view (a : I → G) (invI : I ≃ I)
    (w : Face G I J → F2) (h : G) (u : I → F2) (v : J → F2) :
    overlap (z10 a invI h u v) w =
      localDot (fun i j => u i * v j) (view10 a invI w h) := by
  unfold overlap z10 localDot view10
  have he (i : I) (j : J) :
      (∑ g : G, (if h = a i * g then u (invI i) * v j else 0) * w (g,i,j)) =
      (u (invI i) * v j) * w ((a i)⁻¹ * h,i,j) := by
    simpa using sum_at_corner (a i) 1 h (u (invI i) * v j) (fun g => w (g,i,j))
  simp_rw [he]
  conv_rhs => rw [← invI.sum_comp]
  simp

theorem overlap_z01_view (b : J → G) (invJ : J ≃ J)
    (w : Face G I J → F2) (h : G) (u : I → F2) (v : J → F2) :
    overlap (z01 b invJ h u v) w =
      localDot (fun i j => u i * v j) (view01 b invJ w h) := by
  unfold overlap z01 localDot view01
  have he (i : I) (j : J) :
      (∑ g : G, (if h = g * b j then u i * v (invJ j) else 0) * w (g,i,j)) =
      (u i * v (invJ j)) * w (h * (b j)⁻¹,i,j) := by
    simpa using sum_at_corner 1 (b j) h (u i * v (invJ j)) (fun g => w (g,i,j))
  simp_rw [he]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← invJ.sum_comp]
  simp

end Corners
end FractionalDimension.GKDistance
