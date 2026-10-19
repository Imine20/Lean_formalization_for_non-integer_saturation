import FractionalDimension.WideIndependence

set_option maxHeartbeats 2000000
namespace FractionalDimension.WideCompression
open scoped BigOperators
open FractionalDimension.WideReplacement
noncomputable section
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Normalized occurrence adjacency on the actual outer graph. -/
def baseAdjacency (R : OuterRotation X D) :
    EuclideanSpace ℝ (X × K) →L[ℝ] EuclideanSpace ℝ (X × K) :=
  baseOperator R (fun _ => ContinuousLinearMap.id ℝ _)

/-- Actual fiber action on the base coordinates. -/
def baseFiber (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) : EuclideanSpace ℝ (X × K) →L[ℝ] EuclideanSpace ℝ (X × K) :=
  (extract (Y := Unit)).comp ((fiberOperator (Y := Unit) F hF).comp (embed (Y := Unit)))

@[simp] theorem baseFiber_apply (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (v : EuclideanSpace ℝ (X × K)) (x : X) (k : K) :
    baseFiber F hF v (x,k) = F x (WithLp.toLp 2 (fun k => v (x,k))) k := by
  change (cloudScale Unit)⁻¹ * (∑ a : Unit,
    F x (WithLp.toLp 2 (fun k => (cloudScale Unit)⁻¹ * v (x,k))) k) = _
  simp [cloudScale]

theorem baseFiber_norm (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) : ‖baseFiber F hF‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖extract (fiberOperator F hF (embed (Y := Unit) v))‖ ≤ 1 * ‖v‖
  calc
    _ ≤ ‖fiberOperator F hF (embed (Y := Unit) v)‖ := extractLinear_norm_le _
    _ ≤ ‖embed (Y := Unit) v‖ := fiber_norm_le F hF _
    _ = 1 * ‖v‖ := by simp

theorem baseOperator_eq (R : OuterRotation X D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) (hF : ∀ x, ‖F x‖ ≤ 1) :
    baseOperator R F = baseAdjacency R * baseFiber F hF := by
  ext v p
  rcases p with ⟨x,k⟩
  simp only [ContinuousLinearMap.mul_apply, baseAdjacency, baseOperator_apply,
    ContinuousLinearMap.id_apply, baseFiber_apply]
  rfl

def neighborEquiv (R : OuterRotation X D) (d : D) : (X × K) ≃ (X × K) where
  toFun p := (R.neighbor p.1 d,p.2)
  invFun p := (R.neighbor p.1 (R.inverse d),p.2)
  left_inv p := by simp [R.reverse]
  right_inv p := by
    have h := R.reverse p.1 (R.inverse d)
    rw [R.inverse_involutive] at h
    simp [h]

theorem baseAdjacency_sum (R : OuterRotation X D) :
    baseAdjacency (K := K) R = (Fintype.card D : ℝ)⁻¹ •
      ∑ d : D, permutationOperator (neighborEquiv R d) := by
  ext v p
  simp only [baseAdjacency, baseOperator_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, euclidean_sum_apply]
  change _ = (Fintype.card D : ℝ)⁻¹ * ((∑ d : D, permutationOperator (neighborEquiv R d) v) p)
  rw [euclidean_sum_apply]
  rfl

theorem baseAdjacency_norm (R : OuterRotation X D) : ‖baseAdjacency (K := K) R‖ ≤ 1 := by
  rw [baseAdjacency_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ d : D, ‖permutationOperator (neighborEquiv (K := K) R d)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ _d : D, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => permutationOperator_norm _) (by positivity)
    _ = 1 := by simp [Fintype.card_ne_zero]

section BaseProjection
variable [Nonempty X]

/-- Genuine projection averaging outer vertices while retaining representation coordinates. -/
def baseProjectionLinear : EuclideanSpace ℝ (X × K) →ₗ[ℝ] EuclideanSpace ℝ (X × K) where
  toFun v := WithLp.toLp 2 (fun p => cloudMean (fun k x => v (x,k)) p.2)
  map_add' _ _ := by ext p; simp [cloudMean, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by ext p; simp [cloudMean, ← Finset.mul_sum, mul_left_comm]

def baseProjection : EuclideanSpace ℝ (X × K) →L[ℝ] EuclideanSpace ℝ (X × K) :=
  baseProjectionLinear.toContinuousLinearMap

theorem baseProjection_norm : ‖baseProjection (X := X) (K := K)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hs : ‖baseProjection v‖^2 ≤ ‖v‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x k => (v (x,k))^2)]
    exact Finset.sum_le_sum fun k _ => parallel_energy_le (fun k x => v (x,k)) k
  nlinarith [norm_nonneg (baseProjection v), norm_nonneg v]

/-- Compression decay from the genuine two-step base theorem. Spectral error
and average-fiber bias concern the explicit base adjacency/projection/fiber;
no compressed simulation or wide-product decay is a hypothesis. -/
theorem compressed_subinterval_decay [Nonempty K]
    (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (lX b : ℝ) (hlX : 0 ≤ lX) (hb : 0 ≤ b)
    (herror : ‖baseAdjacency (K := K) R - baseProjection (X := X) (K := K)‖ ≤ lX)
    (hbias : ‖((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp
      (baseProjection (X := X) (K := K))‖ ≤ b)
    (hparam : b + 2*lX ≤ l^2) (r n : ℕ) (hn : r+n ≤ s) :
    ‖(cloudProjection.comp (evolve (wideOperator R t l h hl F hF) r n)).comp
      cloudProjection‖ ≤ l^(2*(n/2)) := by
  rw [projected_subinterval R t l h hl F hF r n hn]
  have hembed : ‖embed (X := X × K) (Y := Fin s → D)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simp
  have hbase : ‖(baseOperator R F)^n‖ ≤ l^(2*(n/2)) := by
    rw [baseOperator_eq R F hF]
    calc
      _ ≤ (b+2*lX)^(n/2) := base_walk_decay (baseAdjacency (K := K) R) (baseProjection (X := X) (K := K))
        (baseFiber F hF) lX b hlX hb (baseAdjacency_norm R)
        (baseProjection_norm (X := X) (K := K)) (baseFiber_norm F hF) herror hbias n
      _ ≤ (l^2)^(n/2) := pow_le_pow_left₀ (by positivity) hparam _
      _ = l^(2*(n/2)) := (pow_mul _ _ _).symm
  calc
    _ ≤ ‖(embed (X := X × K) (Y := Fin s → D)).comp ((baseOperator R F)^n)‖ *
        ‖extract (X := X × K) (Y := Fin s → D)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * l^(2*(n/2))) * 1 := mul_le_mul
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hembed hbase (norm_nonneg _) (by norm_num)))
      extract_norm (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg h.1 _))
    _ = l^(2*(n/2)) := by ring

end BaseProjection
end
end FractionalDimension.WideCompression
