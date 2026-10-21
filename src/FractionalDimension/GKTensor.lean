import FractionalDimension.GKNorm
namespace FractionalDimension.GKDistance
open scoped BigOperators
section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The intersection identity is proved using a linear retraction onto CA.
It requires no assumptions on the relative positions of the binary subspaces. -/
theorem tensor_eq_intersection (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) :
    tensorCode CA CB = colSpace CA ⊓ rowSpace CB := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨u,hu,v,hv,rfl⟩
    constructor
    · intro j
      convert CA.smul_mem (v j) hu using 1
      ext i
      simp [mul_comm]
    · intro i
      exact CB.smul_mem (u i) hv
  · intro x hx
    obtain ⟨P,hP⟩ := CA.subtype.exists_leftInverse_of_injective CA.ker_subtype
    let e : I → I → F2 := fun i k => if k = i then 1 else 0
    have hexp (j : J) : (∑ i : I, x i j • e i) = fun k => x k j := by
      funext k
      simp [e, Finset.sum_apply, smul_eq_mul, mul_ite]
    have hfix (j : J) : P (fun i => x i j) = ⟨fun i => x i j, hx.1 j⟩ := by
      exact LinearMap.congr_fun hP ⟨fun i => x i j, hx.1 j⟩
    have he : x = ∑ i : I, (fun k j => (P (e i)).val k * x i j) := by
      funext k j
      have h := congrArg (fun y : CA => y.val k) (hfix j)
      change (P (fun i => x i j)).val k = x k j at h
      rw [← hexp j, map_sum] at h
      simpa [Finset.sum_apply, mul_comm] using h.symm
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span ⟨(P (e i)).val, (P (e i)).property, x i, hx.2 i, rfl⟩

/-- The ordinary dot product, over the binary field. -/
def dotBilin {K : Type*} [Fintype K] : LinearMap.BilinForm F2 (K → F2) :=
  LinearMap.mk₂ F2 (fun x y => ∑ k, x k * y k)
    (by intro x y z; simp [add_mul, Finset.sum_add_distrib])
    (by intro a x y; simp [mul_assoc, ← Finset.mul_sum])
    (by intro x y z; simp [mul_add, Finset.sum_add_distrib])
    (by intro a x y; simp only [Pi.smul_apply, smul_eq_mul]; simp_rw [show ∀ k, x k * (a * y k) = a * (x k * y k) by intro k; ring]; rw [← Finset.mul_sum])

theorem dotBilin_nondegenerate {K : Type*} [Fintype K] :
    (dotBilin (K := K)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext k
    have h := hx (Pi.single k 1)
    simpa [dotBilin, Pi.single_apply, mul_ite] using h
  · intro x hx
    funext k
    have h := hx (Pi.single k 1)
    simpa [dotBilin, Pi.single_apply, ite_mul] using h

theorem dotBilin_isRefl {K : Type*} [Fintype K] :
    (dotBilin (K := K)).IsRefl := by
  intro x y h
  simpa [dotBilin, mul_comm] using h

theorem binaryDual_involutive {K : Type*} [Fintype K] (C : Submodule F2 (K → F2)) :
    binaryDual (binaryDual C) = C := by
  change (dotBilin (K := K)).orthogonal ((dotBilin (K := K)).orthogonal C) = C
  exact LinearMap.BilinForm.orthogonal_orthogonal dotBilin_nondegenerate dotBilin_isRefl C

/-- The same nondegenerate pairing on a curried rectangular grid. -/
def gridBilin : LinearMap.BilinForm F2 (I → J → F2) :=
  LinearMap.mk₂ F2 localDot
    (by intro x y z; simp [localDot, add_mul, Finset.sum_add_distrib])
    (by intro a x y; simp [localDot, mul_assoc, ← Finset.mul_sum])
    (by intro x y z; simp [localDot, mul_add, Finset.sum_add_distrib])
    (by intro a x y; simp only [localDot, Pi.smul_apply, smul_eq_mul]; simp_rw [show ∀ i j, x i j * (a * y i j) = a * (x i j * y i j) by intros; ring]; simp_rw [← Finset.mul_sum])

noncomputable def gridDual (C : Submodule F2 (I → J → F2)) : Submodule F2 (I → J → F2) :=
  gridBilin.orthogonal C

theorem gridBilin_nondegenerate : (gridBilin (I := I) (J := J)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i j
    change x i j = 0
    have h := hx (fun k l => if k = i then (if l = j then 1 else 0) else 0)
    change localDot x (fun k l => if k = i then (if l = j then 1 else 0) else 0) = 0 at h
    simpa [localDot, mul_ite] using h
  · intro x hx
    funext i j
    change x i j = 0
    have h := hx (fun k l => if k = i then (if l = j then 1 else 0) else 0)
    change localDot (fun k l => if k = i then (if l = j then 1 else 0) else 0) x = 0 at h
    simpa [localDot, ite_mul] using h

theorem gridBilin_isRefl : (gridBilin (I := I) (J := J)).IsRefl := by
  intro x y h
  change localDot x y = 0 at h
  change localDot y x = 0
  simpa [localDot, mul_comm] using h

theorem gridDual_involutive (C : Submodule F2 (I → J → F2)) :
    gridDual (gridDual C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal gridBilin_nondegenerate gridBilin_isRefl C

 theorem gridDual_sup (C D : Submodule F2 (I → J → F2)) :
    gridDual (C ⊔ D) = gridDual C ⊓ gridDual D := by
  ext z
  constructor
  · intro hz
    exact ⟨fun x hx => hz x (Submodule.mem_sup_left hx),
      fun x hx => hz x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hC,hD⟩ x hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hx
    change localDot (c+d) z = 0
    have hc0 : localDot c z = 0 := hC c hc
    have hd0 : localDot d z = 0 := hD d hd
    simpa [localDot, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hc0 hd0

 theorem gridDual_colSpace (CA : Submodule F2 (I → F2)) :
    gridDual (colSpace (J := J) CA) = colSpace (binaryDual CA) := by
  classical
  ext z
  constructor
  · intro hz
    change ∀ j u, u ∈ CA → (∑ i, u i * z i j) = 0
    intro j u hu
    have hm : singleCol j u ∈ colSpace (J := J) CA := by
      change ∀ k, (fun i => singleCol j u i k) ∈ CA
      intro k
      by_cases hk : k = j
      · simpa [singleCol, hk] using hu
      · simp only [singleCol, hk, ite_false]
        exact CA.zero_mem
    have h : localDot (singleCol j u) z = 0 := hz (singleCol j u) hm
    simpa [gridBilin, localDot, singleCol, ite_mul] using h
  · intro hz x hx
    change localDot x z = 0
    unfold localDot
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ => hz j (fun i => x i j) (hx j))

 theorem gridDual_rowSpace (CB : Submodule F2 (J → F2)) :
    gridDual (rowSpace (I := I) CB) = rowSpace (binaryDual CB) := by
  classical
  ext z
  constructor
  · intro hz
    change ∀ i v, v ∈ CB → (∑ j, v j * z i j) = 0
    intro i v hv
    let x : I → J → F2 := fun k j => if k = i then v j else 0
    have hm : x ∈ rowSpace (I := I) CB := by
      change ∀ k, x k ∈ CB
      intro k
      by_cases hk : k = i
      · simpa [x, hk] using hv
      · simp only [x, hk, ite_false]
        exact CB.zero_mem
    have h : localDot x z = 0 := hz x hm
    simpa [gridBilin, localDot, x, ite_mul] using h
  · intro hz x hx
    change localDot x z = 0
    exact Finset.sum_eq_zero (fun i _ => hz i (x i) (hx i))

/-- Exact dual-tensor identity: the local Tanner kernel is the honest sum code. -/
theorem gridDual_tensor (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2)) :
    gridDual (tensorCode CA CB) = colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB) := by
  have h : gridDual (colSpace (J := J) (binaryDual CA) ⊔
      rowSpace (I := I) (binaryDual CB)) = tensorCode CA CB := by
    rw [gridDual_sup, gridDual_colSpace, gridDual_rowSpace,
      binaryDual_involutive, binaryDual_involutive, tensor_eq_intersection]
  rw [← h, gridDual_involutive]

/-- Testing all elementary local products tests the entire local tensor span. -/
theorem mem_gridDual_tensor_iff (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (z : I → J → F2) :
    z ∈ gridDual (tensorCode CA CB) ↔
      ∀ u ∈ CA, ∀ v ∈ CB, localDot (fun i j => u i * v j) z = 0 := by
  constructor
  · intro h u hu v hv
    exact h _ (Submodule.subset_span ⟨u,hu,v,hv,rfl⟩)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,hu,v,hv,rfl⟩ := hx
      exact h u hu v hv
    | zero => change localDot 0 z = 0; simp [localDot]
    | add x y _ _ hx hy =>
      change localDot x z = 0 at hx
      change localDot y z = 0 at hy
      change localDot (x+y) z = 0
      simpa [localDot, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
    | smul a x _ hx =>
      change localDot x z = 0 at hx
      change localDot (a • x) z = 0
      simpa [localDot, mul_assoc, ← Finset.mul_sum] using congrArg (a * ·) hx
end
end FractionalDimension.GKDistance
