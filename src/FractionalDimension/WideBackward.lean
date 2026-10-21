import FractionalDimension.WideCompression

set_option maxHeartbeats 2000000
namespace FractionalDimension.WideBackward
open scoped BigOperators
open FractionalDimension.WideReplacement
noncomputable section

section Adjoint
variable {Z W V : Type*} [Fintype Z] [Fintype W] [Fintype V]

/-- The actual finite real adjoint, constructed from matrix coefficients.
No extra Mathlib objects are compiled to introduce this map. -/
def adjointLinear (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W) :
    EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ Z where
  toFun v := WithLp.toLp 2 (fun z => inner ℝ (T (EuclideanSpace.basisFun Z ℝ z)) v)
  map_add' _ _ := by ext z; simp [inner_add_right]
  map_smul' _ _ := by ext z; simp [inner_smul_right]

def adjoint (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W) :
    EuclideanSpace ℝ W →L[ℝ] EuclideanSpace ℝ Z :=
  (adjointLinear T).toContinuousLinearMap

@[simp] theorem adjoint_apply (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W)
    (v : EuclideanSpace ℝ W) (z : Z) :
    adjoint T v z = inner ℝ (T (EuclideanSpace.basisFun Z ℝ z)) v := rfl

/-- This identity characterizes the adjoint, including nonsymmetric fibers. -/
theorem adjoint_pairing (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W)
    (v : EuclideanSpace ℝ W) (w : EuclideanSpace ℝ Z) :
    inner ℝ (adjoint T v) w = inner ℝ v (T w) := by
  have he : (∑ z, w z • EuclideanSpace.basisFun Z ℝ z) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun Z ℝ).sum_repr w
  rw [PiLp.inner_apply]
  simp only [adjoint_apply, RCLike.inner_apply, conj_trivial]
  conv_rhs => rw [← he, map_sum]
  simp only [inner_sum, map_smul, inner_smul_right]
  apply Finset.sum_congr rfl
  intro z _
  rw [real_inner_comm (T _) v]

theorem adjoint_unique (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W)
    (S : EuclideanSpace ℝ W →L[ℝ] EuclideanSpace ℝ Z)
    (h : ∀ v w, inner ℝ (S v) w = inner ℝ v (T w)) : S = adjoint T := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [h, adjoint_pairing]

theorem adjoint_comp (T : EuclideanSpace ℝ W →L[ℝ] EuclideanSpace ℝ V)
    (S : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W) :
    adjoint (T.comp S) = (adjoint S).comp (adjoint T) := by
  symm
  apply adjoint_unique
  intro v w
  simp only [ContinuousLinearMap.comp_apply, adjoint_pairing]

theorem adjoint_norm_le (T : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W) :
    ‖adjoint T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hi := adjoint_pairing T v (adjoint T v)
  rw [real_inner_self_eq_norm_sq] at hi
  have hc := real_inner_le_norm v (T (adjoint T v))
  have ht := T.le_opNorm (adjoint T v)
  have hm := mul_le_mul_of_nonneg_left ht (norm_nonneg v)
  have hn := norm_nonneg (adjoint T v)
  have hp : 0 ≤ ‖T‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem adjoint_id : adjoint (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Z)) =
    ContinuousLinearMap.id ℝ _ := by
  symm
  apply adjoint_unique
  intro v w
  rfl

theorem adjoint_sub (T S : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ W) :
    adjoint (T-S) = adjoint T - adjoint S := by
  symm
  apply adjoint_unique
  intro v w
  simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right, adjoint_pairing]

/-- A pullback permutation has the inverse pullback as its actual adjoint. -/
theorem adjoint_permutation (e : Z ≃ Z) :
    adjoint (permutationOperator e) = permutationOperator e.symm := by
  symm
  apply adjoint_unique
  intro v w
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ z, w z * v (e.symm z)) = ∑ z, w (e z) * v z
  calc
    _ = ∑ z, w (e z) * v (e.symm (e z)) :=
      (Equiv.sum_comp e (fun z => w z * v (e.symm z))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [e.symm_apply_apply]

end Adjoint

section Projection
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Cloud averaging is self-adjoint for the unweighted Euclidean inner product. -/
theorem adjoint_cloudProjection :
    adjoint (cloudProjection (X := X) (Y := Y)) = cloudProjection := by
  symm
  apply adjoint_unique
  intro v w
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y, w (x,y) * ((Fintype.card Y : ℝ)⁻¹ * ∑ z, v (x,z))) =
    ∑ y, ((Fintype.card Y : ℝ)⁻¹ * ∑ z, w (x,z)) * v (x,y)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Projection

section Backward
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Operator version of the already proved forward orthogonal step bound. -/
theorem wide_orthogonal_opNorm (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) :
    ‖(wideOperator R t l h hl F hF n).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) - cloudProjection)‖ ≤ l := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ h.1
  intro v
  have hb := orthogonal_step_bound
    (auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl)
    (cloudProjection (X := X × K) (Y := Fin s → D))
    (fiberOperator (Y := Fin s → D) F hF)
    (permutationOperator (liftedRotation (K := K) R
      ⟨n % s, Nat.mod_lt _ (NeZero.pos s)⟩)) l
    cloudProjection_idempotent cloudComplement_norm
    (fiberOperator_norm F hF)
    (permutationOperator_norm (liftedRotation (K := K) R
      ⟨n % s, Nat.mod_lt _ (NeZero.pos s)⟩)) h.1
    (auxiliaryOperator_error (X := X × K) (fun j => (t j)⁻¹) l h hl) v
  simpa only [wideOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply] using hb

/-- The backward contraction has Q on the LEFT of the actual adjoint.
It follows by adjointing L Q, without commuting rotation with projection. -/
theorem wide_backward_step (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) - cloudProjection).comp
      (adjoint (wideOperator R t l h hl F hF n))‖ ≤ l := by
  have he : adjoint ((wideOperator R t l h hl F hF n).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) - cloudProjection)) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) - cloudProjection).comp
        (adjoint (wideOperator R t l h hl F hF n)) := by
    rw [adjoint_comp, adjoint_sub, adjoint_id, adjoint_cloudProjection]
  rw [← he]
  exact (adjoint_norm_le _).trans (wide_orthogonal_opNorm R t l h hl F hF n)

/-- Last-exit residual starts at the terminal vector. Projection occurs AFTER
an adjoint step. This is intentionally different from the forward residual. -/
noncomputable def backwardResidual (L : ℕ → EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
    EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (w : EuclideanSpace ℝ ((X × K) × (Fin s → D))) : ℕ →
      EuclideanSpace ℝ ((X × K) × (Fin s → D))
  | 0 => w
  | n+1 => (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) -
      (cloudProjection (X := X × K) (Y := Fin s → D)))
      (adjoint (L (s-1-n)) (backwardResidual L w n))

/-- Adjoint factor order for the actual operator. Rotation contributes its
inverse permutation; the fiber contributes its genuine matrix transpose. -/
theorem wide_adjoint_factorization (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) :
    adjoint (wideOperator R t l h hl F hF n) =
      ((adjoint (auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl)).comp
        (adjoint (fiberOperator (Y := Fin s → D) F hF))).comp
      (permutationOperator (liftedRotation (K := K) R
        ⟨n%s, Nat.mod_lt _ (NeZero.pos s)⟩).symm) := by
  classical
  unfold wideOperator
  rw [adjoint_comp, adjoint_comp, adjoint_permutation]

/-- Genuine backward residual estimate for the concrete finite factors. -/
theorem wide_backward_residual_decay (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (w : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (n : ℕ) :
    ‖backwardResidual (wideOperator R t l h hl F hF) w n‖ ≤ l^n * ‖w‖ := by
  induction n with
  | zero => simp [backwardResidual]
  | succ n ih =>
    let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ((X × K) × (Fin s → D))) - cloudProjection).comp
      (adjoint (wideOperator R t l h hl F hF (s-1-n)))
    change ‖T (backwardResidual (wideOperator R t l h hl F hF) w n)‖ ≤ _
    calc
      _ ≤ ‖T‖ * ‖backwardResidual (wideOperator R t l h hl F hF) w n‖ := T.le_opNorm _
      _ ≤ l * (l^n * ‖w‖) := mul_le_mul
        (wide_backward_step R t l h hl F hF _) ih (norm_nonneg _) h.1
      _ = l^(n+1) * ‖w‖ := by ring

end Backward

section LastExit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Residual for a post-step projection, as needed in the backward direction. -/
noncomputable def postResidual (M : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (w : E) : ℕ → E
  | 0 => w
  | n+1 => M n (postResidual M P w n) - P (M n (postResidual M P w n))

/-- Exact last-exit algebra. Applied to the reverse sequence of actual adjoints,
this separates the last visit to the parallel subspace without any commutation. -/
theorem last_exit (M : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (w : E) (n : ℕ) :
    evolve M 0 n w = postResidual M P w n +
      ∑ i ∈ Finset.range n, evolve M (i+1) (n-1-i)
        (P (M i (postResidual M P w i))) := by
  induction n with
  | zero => simp [evolve, postResidual]
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range n, evolve M (i+1) (n-i)
        (P (M i (postResidual M P w i)))) =
        M n (∑ i ∈ Finset.range n, evolve M (i+1) (n-1-i)
          (P (M i (postResidual M P w i)))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hn : n-i = (n-1-i)+1 := by omega
      rw [hn, evolve]
      simp only [show i+1+(n-1-i) = n by omega, ContinuousLinearMap.comp_apply]
    simp only [evolve, zero_add, ContinuousLinearMap.comp_apply]
    rw [ih, map_add, Finset.sum_range_succ]
    simp only [show n+1-1 = n by omega, Nat.sub_self, evolve,
      ContinuousLinearMap.id_apply, postResidual]
    rw [hs]
    abel

end LastExit

section ActualLastExit
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]

theorem backwardResidual_eq_postResidual
    (L : ℕ → EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
      EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (w : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (n : ℕ) :
    backwardResidual L w n =
      postResidual (fun i => adjoint (L (s-1-i))) cloudProjection w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [backwardResidual, postResidual,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ih]

/-- Exact backward last-exit decomposition, instantiated with actual adjoints. -/
theorem actual_backward_last_exit
    (L : ℕ → EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
      EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (w : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (n : ℕ) :
    evolve (fun i => adjoint (L (s-1-i))) 0 n w = backwardResidual L w n +
      ∑ i ∈ Finset.range n, evolve (fun i => adjoint (L (s-1-i))) (i+1) (n-1-i)
        (cloudProjection (adjoint (L (s-1-i)) (backwardResidual L w i))) := by
  simp only [backwardResidual_eq_postResidual]
  exact last_exit _ cloudProjection w n

end ActualLastExit

/-- The floor loss in the middle compression costs at most one power. -/
theorem double_exponent (s r i : ℕ) (hri : r ≤ i) (his : i < s) :
    s-3 ≤ 2*((i-r)/2) + r + (s-i-1) := by omega

/-- This is the precise monotonicity direction for the double-interface terms. -/
theorem double_power_bound (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (s r i : ℕ) (hri : r ≤ i) (his : i < s) :
    l^(2*((i-r)/2)) * l^r * l^(s-i-1) ≤ l^(s-3) := by
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_of_le_one hl hl1 (double_exponent s r i hri his)

end
end FractionalDimension.WideBackward
