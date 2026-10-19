import FractionalDimension.CayleyWords
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite wide replacement machinery. No amplification conclusion is an input. -/
set_option maxHeartbeats 2000000

namespace FractionalDimension.WideReplacement
open scoped BigOperators
noncomputable section

section Operators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-step estimate underlying JMRW Theorem 3.1. `P` is the
constant-block projection; the hypotheses describe adjacency error and bias. -/
theorem two_step_bound (A P F : E →L[ℝ] E) (l b : ℝ)
    (hl : 0 ≤ l) (hA : ‖A‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hF : ‖F‖ ≤ 1) (herror : ‖A - P‖ ≤ l)
    (hbias : ‖(P.comp F).comp P‖ ≤ b) :
    ‖(A.comp F).comp A‖ ≤ b + 2 * l := by
  have hid : (A.comp F).comp A = (P.comp F).comp P +
      ((A - P).comp F).comp P + (A.comp F).comp (A - P) := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hleft : ‖((A - P).comp F).comp P‖ ≤ l := by
    calc
      _ ≤ ‖(A - P).comp F‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (l * 1) * 1 := mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul herror hF (norm_nonneg _) hl))
        hP (norm_nonneg _) (mul_nonneg hl (by norm_num))
      _ = l := by ring
  have hright : ‖(A.comp F).comp (A - P)‖ ≤ l := by
    calc
      _ ≤ ‖A.comp F‖ * ‖A - P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 * 1) * l := mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA hF (norm_nonneg _) (by norm_num)))
        herror (norm_nonneg _) (by norm_num)
      _ = l := by ring
  rw [hid]
  calc
    _ ≤ ‖(P.comp F).comp P + ((A - P).comp F).comp P‖ +
        ‖(A.comp F).comp (A - P)‖ := norm_add_le _ _
    _ ≤ (‖(P.comp F).comp P‖ + ‖((A - P).comp F).comp P‖) +
        ‖(A.comp F).comp (A - P)‖ := add_le_add_right (norm_add_le _ _) _
    _ ≤ b + l + l := add_le_add (add_le_add hbias hleft) hright
    _ = b + 2 * l := by ring

/-- Two-step contraction implies the floor(n/2) decay used inside 4.13. -/
theorem powers_from_two_steps [Nontrivial E] (T : E →L[ℝ] E) (q : ℝ) (hq : 0 ≤ q)
    (hT : ‖T‖ ≤ 1) (hT2 : ‖T^2‖ ≤ q) (n : ℕ) :
    ‖T^n‖ ≤ q^(n / 2) := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  calc
    ‖T^n‖ = ‖(T^2)^(n / 2) * T^(n % 2)‖ := by
      conv_lhs => rw [hn]
      rw [pow_add, pow_mul]
    _ ≤ ‖(T^2)^(n / 2)‖ * ‖T^(n % 2)‖ := norm_mul_le _ _
    _ ≤ q^(n / 2) * 1 := mul_le_mul
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hT2 _))
      ((norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg T) hT (n % 2)))
      (norm_nonneg _) (pow_nonneg hq _)
    _ = q^(n / 2) := mul_one _

/-- Complete dimension-independent base-walk estimate used by JMRW 4.13.
The constant-block bias and adjacency error are distinct concrete quantities. -/
theorem base_walk_decay [Nontrivial E] (A P F : E →L[ℝ] E) (l b : ℝ)
    (hl : 0 ≤ l) (hb : 0 ≤ b) (hA : ‖A‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hF : ‖F‖ ≤ 1) (herror : ‖A - P‖ ≤ l)
    (hbias : ‖(P.comp F).comp P‖ ≤ b) (n : ℕ) :
    ‖(A * F)^n‖ ≤ (b + 2 * l)^(n / 2) := by
  have hAF : ‖A * F‖ ≤ 1 := by
    calc
      _ ≤ ‖A‖ * ‖F‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hA hF (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have hsq : ‖(A * F)^2‖ ≤ b + 2 * l := by
    have hid : (A * F)^2 = ((A.comp F).comp A).comp F := by
      ext v
      rfl
    rw [hid]
    calc
      _ ≤ ‖(A.comp F).comp A‖ * ‖F‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (b + 2 * l) * 1 := mul_le_mul
        (two_step_bound A P F l b hl hA hP hF herror hbias) hF
        (norm_nonneg _) (by positivity)
      _ = b + 2 * l := mul_one _
  exact powers_from_two_steps (A * F) (b + 2 * l) (by positivity) hAF hsq n

/-- A projected auxiliary step: no contraction is postulated for the wide
product. It follows from the auxiliary error and projection identities. -/
theorem orthogonal_step_bound (A P F R : E →L[ℝ] E) (l : ℝ)
    (hP2 : P.comp P = P)
    (hQ : ‖ContinuousLinearMap.id ℝ E - P‖ ≤ 1)
    (hF : ‖F‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hl : 0 ≤ l) (herror : ‖A - P‖ ≤ l)
    (v : E) : ‖R (F (A (v - P v)))‖ ≤ l * ‖v‖ := by
  have hp : P (v - P v) = 0 := by
    have h := congrArg (fun T : E →L[ℝ] E => T v) hP2
    simpa only [ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero] using h.symm
  have he : A (v - P v) = (A - P) (v - P v) := by
    simp [ContinuousLinearMap.sub_apply, hp]
  have hv : ‖v - P v‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ E - P‖ * ‖v‖ :=
        (ContinuousLinearMap.id ℝ E - P).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have ha : ‖A (v - P v)‖ ≤ l * ‖v‖ := by
    rw [he]
    calc
      _ ≤ ‖A - P‖ * ‖v - P v‖ := (A - P).le_opNorm _
      _ ≤ l * ‖v‖ := mul_le_mul herror hv (norm_nonneg _) hl
  calc
    _ ≤ ‖R‖ * ‖F (A (v - P v))‖ := R.le_opNorm _
    _ ≤ 1 * ‖F (A (v - P v))‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ ≤ 1 * (‖F‖ * ‖A (v - P v)‖) := mul_le_mul_of_nonneg_left (F.le_opNorm _) (by norm_num)
    _ ≤ 1 * (1 * (l * ‖v‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hF ha (norm_nonneg _) (by norm_num)) (by norm_num)
    _ = l * ‖v‖ := by ring

/-- Ordered operator segment: the latest operator acts on the left. -/
noncomputable def evolve (L : ℕ → E →L[ℝ] E) (start : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n + 1 => (L (start + n)).comp (evolve L start n)

/-- The trajectory that remains in the block-orthogonal component. -/
noncomputable def residual (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (v : E) : ℕ → E
  | 0 => v
  | n + 1 => L n (residual L P v n - P (residual L P v n))

/-- Forward block-orthogonal residual decay, derived from actual auxiliary
error and contractive rotations/fiber operators. -/
theorem residual_decay (A P F : E →L[ℝ] E) (R : ℕ → E →L[ℝ] E)
    (l : ℝ) (hP2 : P.comp P = P)
    (hQ : ‖ContinuousLinearMap.id ℝ E - P‖ ≤ 1)
    (hF : ‖F‖ ≤ 1) (hR : ∀ i, ‖R i‖ ≤ 1)
    (hl : 0 ≤ l) (herror : ‖A - P‖ ≤ l) (v : E) (n : ℕ) :
    ‖residual (fun i => (R i).comp (F.comp A)) P v n‖ ≤ l^n * ‖v‖ := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    simp only [residual, ContinuousLinearMap.comp_apply]
    calc
      _ ≤ l * ‖residual (fun i => (R i).comp (F.comp A)) P v n‖ :=
        orthogonal_step_bound A P F (R n) l hP2 hQ hF (hR n) hl herror _
      _ ≤ l * (l^n * ‖v‖) := mul_le_mul_of_nonneg_left ih hl
      _ = l^(n + 1) * ‖v‖ := by ring

/-- Exact first-entry decomposition (the forward identity of JMRW 4.12).
No commutation or spectral bound is assumed. -/
theorem first_entry (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (v : E) (n : ℕ) :
    evolve L 0 n v = residual L P v n +
      ∑ i ∈ Finset.range n, evolve L i (n - i) (P (residual L P v i)) := by
  induction n with
  | zero => simp [evolve, residual]
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range n,
        evolve L i (n + 1 - i) (P (residual L P v i))) =
        L n (∑ i ∈ Finset.range n, evolve L i (n - i) (P (residual L P v i))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      have hn : n + 1 - i = (n - i) + 1 := by omega
      simp only [hn, evolve, ContinuousLinearMap.comp_apply,
        Nat.add_sub_of_le hin]
    simp only [evolve, zero_add, ContinuousLinearMap.comp_apply]
    rw [ih, map_add, Finset.sum_range_succ, hs]
    simp only [show n + 1 - n = 1 by omega, evolve, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, residual, map_sub]
    abel

end Operators
section Clouds
variable {X Y : Type*} [Fintype Y] [Nonempty Y]

/-- Orthogonal projection onto functions constant on each Y-cloud. -/
def cloudMean (v : X → Y → ℝ) (x : X) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ y, v x y

def parallel (v : X → Y → ℝ) : X → Y → ℝ := fun x _ => cloudMean v x

def perpendicular (v : X → Y → ℝ) : X → Y → ℝ := v - parallel v

@[simp] theorem mean_parallel (v : X → Y → ℝ) (x : X) :
    cloudMean (parallel v) x = cloudMean v x := by
  simp [cloudMean, parallel, Fintype.card_ne_zero]

@[simp] theorem mean_perpendicular (v : X → Y → ℝ) (x : X) :
    cloudMean (perpendicular v) x = 0 := by
  simp [cloudMean, perpendicular, parallel, Finset.sum_sub_distrib,
    Fintype.card_ne_zero]

theorem sum_perpendicular (v : X → Y → ℝ) (x : X) :
    ∑ y, perpendicular v x y = 0 := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := mean_perpendicular v x
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc)

theorem cloud_orthogonal (v w : X → Y → ℝ) (x : X) :
    ∑ y, parallel v x y * perpendicular w x y = 0 := by
  simp only [parallel, ← Finset.mul_sum, sum_perpendicular, mul_zero]

/-- Exact Pythagorean identity in finite real Euclidean space, cloud by cloud. -/
theorem cloud_pythagoras (v : X → Y → ℝ) (x : X) :
    ∑ y, (v x y)^2 = (∑ y, (parallel v x y)^2) +
      ∑ y, (perpendicular v x y)^2 := by
  have h := cloud_orthogonal v v x
  have he : ∀ y, (v x y)^2 = (parallel v x y)^2 +
      (perpendicular v x y)^2 + 2 * (parallel v x y * perpendicular v x y) := by
    intro y
    simp only [perpendicular, Pi.sub_apply]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  ring

theorem parallel_energy_le (v : X → Y → ℝ) (x : X) :
    (∑ y, (parallel v x y)^2) ≤ ∑ y, (v x y)^2 := by
  have h := cloud_pythagoras v x
  have hpos : 0 ≤ ∑ y, (perpendicular v x y)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem perpendicular_energy_le (v : X → Y → ℝ) (x : X) :
    (∑ y, (perpendicular v x y)^2) ≤ ∑ y, (v x y)^2 := by
  have h := cloud_pythagoras v x
  have hpos : 0 ≤ ∑ y, (parallel v x y)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Clouds

section EuclideanClouds
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Finite real Euclidean realization of the block-constant projection. -/
def cloudLinear : EuclideanSpace ℝ (X × Y) →ₗ[ℝ] EuclideanSpace ℝ (X × Y) where
  toFun v := WithLp.toLp 2 (fun p => cloudMean (fun x y => v (x,y)) p.1)
  map_add' v w := by
    ext p
    simp [cloudMean, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext p
    simp [cloudMean, ← Finset.mul_sum, mul_assoc, mul_left_comm]

theorem euclidean_energy (v : EuclideanSpace ℝ (X × Y)) :
    ‖v‖^2 = ∑ x, ∑ y, (v (x,y))^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

theorem cloudLinear_norm_le (v : EuclideanSpace ℝ (X × Y)) :
    ‖cloudLinear v‖ ≤ ‖v‖ := by
  have hs : ‖cloudLinear v‖^2 ≤ ‖v‖^2 := by
    rw [euclidean_energy, euclidean_energy]
    exact Finset.sum_le_sum fun x _ => parallel_energy_le (fun x y => v (x,y)) x
  nlinarith [norm_nonneg v, norm_nonneg (cloudLinear v)]

def cloudProjection : EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ (X × Y) :=
  cloudLinear.mkContinuous 1 (fun v => by simpa using cloudLinear_norm_le v)

theorem cloudProjection_norm : ‖(cloudProjection :
    EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ (X × Y))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa [cloudProjection] using cloudLinear_norm_le v

theorem cloudProjection_idempotent :
    (cloudProjection : EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ (X × Y)).comp
      cloudProjection = cloudProjection := by
  ext v p
  exact mean_parallel (fun x y => v (x,y)) p.1

theorem cloudComplement_norm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (X × Y)) -
    cloudProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hs : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (X × Y)) -
      (cloudProjection (X := X) (Y := Y))) v‖^2 ≤ ‖v‖^2 := by
    rw [euclidean_energy, euclidean_energy]
    exact Finset.sum_le_sum fun x _ => perpendicular_energy_le (fun x y => v (x,y)) x
  have hn := norm_nonneg ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (X × Y)) -
      (cloudProjection (X := X) (Y := Y))) v)
  simp only [one_mul]
  nlinarith [norm_nonneg v]

end EuclideanClouds

section Auxiliary
variable {X Y J : Type*} [Fintype X] [Group Y] [Fintype Y]
  [Fintype J] [Nonempty J]

/-- Actual normalized auxiliary Cayley adjacency on every cloud. -/
def auxiliary (t : J → Y) (v : X → Y → ℝ) : X → Y → ℝ :=
  fun x => CongruenceExpanders.normalizedAdj t (v x)

theorem auxiliary_parallel (t : J → Y) (v : X → Y → ℝ) :
    auxiliary t (parallel v) = parallel v := by
  funext x y
  simp [auxiliary, CongruenceExpanders.normalizedAdj, GKDistance.leftAdj,
    parallel, Fintype.card_ne_zero]

theorem parallel_auxiliary (t : J → Y) (v : X → Y → ℝ) :
    parallel (auxiliary t v) = parallel v := by
  funext x y
  have hreindex : ∀ j, (∑ z : Y, v x (t j * z)) = ∑ z : Y, v x z :=
    fun j => Equiv.sum_comp (Equiv.mulLeft (t j)) (v x)
  simp only [parallel, cloudMean, auxiliary, CongruenceExpanders.normalizedAdj,
    GKDistance.leftAdj]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem auxiliary_sub (t : J → Y) (v w : X → Y → ℝ) :
    auxiliary t (v - w) = auxiliary t v - auxiliary t w := by
  funext x y
  simp [auxiliary, CongruenceExpanders.normalizedAdj, GKDistance.leftAdj,
    Finset.sum_sub_distrib, mul_sub]

/-- Tensoring the auxiliary spectral estimate with an arbitrary finite real
coordinate space has no dimension loss. X may include any representation index. -/
theorem auxiliary_perpendicular_decay (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l)
    (v : X → Y → ℝ) :
    (∑ x, ∑ y, (auxiliary t (perpendicular v) x y)^2) ≤
      l^2 * ∑ x, ∑ y, (perpendicular v x y)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  exact h.2 (perpendicular v x) (sum_perpendicular v x)

/-- Actual auxiliary adjacency differs from cloud projection by a contraction
with the same spectral parameter, uniformly in the number of fibers. -/
theorem auxiliary_error_energy_le (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l)
    (v : X → Y → ℝ) :
    (∑ x, ∑ y, (auxiliary t v x y - parallel v x y)^2) ≤
      l^2 * ∑ x, ∑ y, (v x y)^2 := by
  have he : auxiliary t (perpendicular v) = auxiliary t v - parallel v := by
    rw [perpendicular, auxiliary_sub, auxiliary_parallel]
  have hsmall := auxiliary_perpendicular_decay t l h v
  rw [he] at hsmall
  exact hsmall.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => perpendicular_energy_le v x) (sq_nonneg l))

theorem auxiliary_energy_le (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l)
    (hl : l ≤ 1) (v : X → Y → ℝ) (x : X) :
    (∑ y, (auxiliary t v x y)^2) ≤ ∑ y, (v x y)^2 := by
  have hp := parallel_auxiliary t v
  have hperp : perpendicular (auxiliary t v) = auxiliary t (perpendicular v) := by
    rw [perpendicular, hp, perpendicular, auxiliary_sub, auxiliary_parallel]
  have he := cloud_pythagoras (auxiliary t v) x
  rw [hp, hperp] at he
  have hv := cloud_pythagoras v x
  have hs := h.2 (perpendicular v x) (sum_perpendicular v x)
  have hn : 0 ≤ ∑ y, (perpendicular v x y)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2 : l^2 ≤ 1 := by nlinarith [h.1]
  change (∑ y, (auxiliary t (perpendicular v) x y)^2) ≤
    l^2 * ∑ y, (perpendicular v x y)^2 at hs
  nlinarith [mul_le_mul_of_nonneg_right hl2 hn]

/-- Concrete finite Euclidean linear map of the auxiliary graph. -/
def auxiliaryLinear (t : J → Y) :
    EuclideanSpace ℝ (X × Y) →ₗ[ℝ] EuclideanSpace ℝ (X × Y) where
  toFun v := WithLp.toLp 2 (fun p => auxiliary t (fun x y => v (x,y)) p.1 p.2)
  map_add' v w := by
    ext p
    simp [auxiliary, CongruenceExpanders.normalizedAdj, GKDistance.leftAdj,
      Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext p
    simp [auxiliary, CongruenceExpanders.normalizedAdj, GKDistance.leftAdj,
      ← Finset.mul_sum, mul_left_comm]

theorem auxiliaryLinear_norm_le (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l)
    (hl : l ≤ 1) (v : EuclideanSpace ℝ (X × Y)) :
    ‖auxiliaryLinear t v‖ ≤ ‖v‖ := by
  have hs : ‖auxiliaryLinear t v‖^2 ≤ ‖v‖^2 := by
    rw [euclidean_energy, euclidean_energy]
    exact Finset.sum_le_sum fun x _ => auxiliary_energy_le t l h hl (fun x y => v (x,y)) x
  nlinarith [norm_nonneg v, norm_nonneg (auxiliaryLinear t v)]

def auxiliaryOperator (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l)
    (hl : l ≤ 1) : EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ (X × Y) :=
  (auxiliaryLinear t).mkContinuous 1 (fun v => by simpa using auxiliaryLinear_norm_le t l h hl v)

theorem auxiliaryOperator_norm (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l) (hl : l ≤ 1) :
    ‖(auxiliaryOperator (X := X) t l h hl)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa [auxiliaryOperator] using auxiliaryLinear_norm_le t l h hl v

theorem auxiliaryOperator_error (t : J → Y) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj t) l) (hl : l ≤ 1) :
    ‖auxiliaryOperator (X := X) t l h hl - cloudProjection‖ ≤ l := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.1
  intro v
  let Q : EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ (X × Y) :=
    auxiliaryOperator t l h hl - cloudProjection
  have hs : ‖Q v‖^2 ≤ (l * ‖v‖)^2 := by
    rw [euclidean_energy, mul_pow, euclidean_energy]
    exact auxiliary_error_energy_le t l h (fun x y => v (x,y))
  have hn := norm_nonneg (Q v)
  have hp : 0 ≤ l * ‖v‖ := mul_nonneg h.1 (norm_nonneg v)
  change ‖Q v‖ ≤ l * ‖v‖
  nlinarith

end Auxiliary

section EuclideanPermutations
variable {Z : Type*} [Fintype Z]

def permutationLinear (e : Z ≃ Z) : EuclideanSpace ℝ Z →ₗ[ℝ] EuclideanSpace ℝ Z where
  toFun v := WithLp.toLp 2 (fun z => v (e z))
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

theorem permutation_norm (e : Z ≃ Z) (v : EuclideanSpace ℝ Z) :
    ‖permutationLinear e v‖ = ‖v‖ := by
  have hs : ‖permutationLinear e v‖^2 = ‖v‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e (fun z => ‖v z‖^2)
  nlinarith [norm_nonneg (permutationLinear e v), norm_nonneg v]

def permutationOperator (e : Z ≃ Z) : EuclideanSpace ℝ Z →L[ℝ] EuclideanSpace ℝ Z :=
  (permutationLinear e).mkContinuous 1 (fun v => by simp [permutation_norm])

theorem permutationOperator_norm (e : Z ≃ Z) : ‖permutationOperator e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simp [permutationOperator, permutation_norm]

end EuclideanPermutations

section FiberOperators
variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

def fiberLinear (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) :
    EuclideanSpace ℝ ((X × K) × Y) →ₗ[ℝ] EuclideanSpace ℝ ((X × K) × Y) where
  toFun v := WithLp.toLp 2 (fun p =>
    F p.1.1 (WithLp.toLp 2 (fun k => v ((p.1.1, k), p.2))) p.1.2)
  map_add' v w := by
    ext p
    change F _ (WithLp.toLp 2 (fun k => v ((p.1.1,k),p.2) + w ((p.1.1,k),p.2))) _ = _
    rw [show WithLp.toLp 2 (fun k => v ((p.1.1,k),p.2) + w ((p.1.1,k),p.2)) =
      WithLp.toLp 2 (fun k => v ((p.1.1,k),p.2)) +
      WithLp.toLp 2 (fun k => w ((p.1.1,k),p.2)) from rfl, map_add]
    rfl
  map_smul' c v := by
    ext p
    change F _ (WithLp.toLp 2 (fun k => c * v ((p.1.1,k),p.2))) _ = _
    rw [show WithLp.toLp 2 (fun k => c * v ((p.1.1,k),p.2)) =
      c • WithLp.toLp 2 (fun k => v ((p.1.1,k),p.2)) from rfl, map_smul]
    rfl

theorem fiber_norm_le (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (v : EuclideanSpace ℝ ((X × K) × Y)) :
    ‖fiberLinear F v‖ ≤ ‖v‖ := by
  have hlocal (x : X) (y : Y) :
      (∑ k, (F x (WithLp.toLp 2 (fun k => v ((x,k),y))) k)^2) ≤
        ∑ k, (v ((x,k),y))^2 := by
    let w : EuclideanSpace ℝ K := WithLp.toLp 2 (fun k => v ((x,k),y))
    have hn : ‖F x w‖ ≤ ‖w‖ := by
      calc
        _ ≤ ‖F x‖ * ‖w‖ := (F x).le_opNorm w
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hF x) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    have hs : ‖F x w‖^2 ≤ ‖w‖^2 := by nlinarith [norm_nonneg (F x w), norm_nonneg w]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, w] using hs
  have hs : ‖fiberLinear F v‖^2 ≤ ‖v‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Real.norm_eq_abs, sq_abs]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k y => (v ((x,k),y))^2)]
    exact Finset.sum_le_sum fun y _ => hlocal x y
  nlinarith [norm_nonneg (fiberLinear F v), norm_nonneg v]

def fiberOperator (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    EuclideanSpace ℝ ((X × K) × Y) →L[ℝ] EuclideanSpace ℝ ((X × K) × Y) :=
  (fiberLinear F).mkContinuous 1 (fun v => by simpa using fiber_norm_le F hF v)

theorem fiberOperator_norm (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) : ‖fiberOperator (Y := Y) F hF‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa [fiberOperator] using fiber_norm_le F hF v

@[simp] theorem euclidean_sum_apply {J : Type*} [Fintype J]
    (v : J → EuclideanSpace ℝ K) (k : K) :
    (∑ j, v j) k = ∑ j, v j k :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : K => ℝ) k) v Finset.univ

/-- Cloud averaging commutes with the operator-valued fiber action. -/
theorem fiber_cloud_commute [Nonempty Y]
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    (cloudProjection : EuclideanSpace ℝ ((X × K) × Y) →L[ℝ] _).comp
      (fiberOperator F hF) = (fiberOperator F hF).comp cloudProjection := by
  ext v p
  rcases p with ⟨⟨x,k⟩,y⟩
  have he : WithLp.toLp 2 (fun k => cloudMean (fun xk y => v (xk,y)) (x,k)) =
      (Fintype.card Y : ℝ)⁻¹ • ∑ y : Y, WithLp.toLp 2 (fun k => v ((x,k),y)) := by
    ext k
    simp [cloudMean]
  change (Fintype.card Y : ℝ)⁻¹ *
    (∑ y : Y, F x (WithLp.toLp 2 (fun k => v ((x,k),y))) k) =
      F x (WithLp.toLp 2 (fun k => cloudMean (fun xk y => v (xk,y)) (x,k))) k
  rw [he, map_smul, map_sum]
  simp

end FiberOperators

section Rotations
variable {X D : Type*} {s : ℕ} [DecidableEq D]

/-- A genuine locally invertible outer graph with occurrence labels D. -/
structure OuterRotation (X D : Type*) where
  neighbor : X → D → X
  inverse : D ≃ D
  inverse_involutive : Function.Involutive inverse
  reverse : ∀ x d, neighbor (neighbor x d) (inverse d) = x

/-- The exact coordinate rotation in JMRW Definition 4.5. -/
def rotate (R : OuterRotation X D) (i : Fin s) (p : X × (Fin s → D)) :
    X × (Fin s → D) :=
  (R.neighbor p.1 (p.2 i), Function.update p.2 i (R.inverse (p.2 i)))

theorem rotate_involutive (R : OuterRotation X D) (i : Fin s) :
    Function.Involutive (rotate R i) := by
  intro ⟨x, a⟩
  apply Prod.ext
  · simp [rotate, R.reverse]
  · funext j
    by_cases h : j = i
    · subst j
      simpa [rotate] using R.inverse_involutive (a i)
    · simp [rotate, Function.update_of_ne h]

def rotationEquiv (R : OuterRotation X D) (i : Fin s) :
    (X × (Fin s → D)) ≃ (X × (Fin s → D)) :=
  ⟨rotate R i, rotate R i, rotate_involutive R i, rotate_involutive R i⟩

/-- Auxiliary Cayley step occurs before rotation, with its full coordinate tuple. -/
def wideStep [Group D] (R : OuterRotation X D) (i : Fin s)
    (t : Fin s → D) (p : X × (Fin s → D)) : X × (Fin s → D) :=
  rotate R i (p.1, t * p.2)

/-- Reassociate coordinates while keeping the representation coordinate fixed. -/
def shuffle {K : Type*} : ((X × K) × (Fin s → D)) ≃ ((X × (Fin s → D)) × K) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def liftedRotation {K : Type*} (R : OuterRotation X D) (i : Fin s) :
    ((X × K) × (Fin s → D)) ≃ ((X × K) × (Fin s → D)) :=
  shuffle.trans (((rotationEquiv R i).prodCongr (Equiv.refl K)).trans shuffle.symm)

end Rotations
section WideEuclideanOperators
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]

/-- Actual s-wide operators on finite real Euclidean coordinates.
Auxiliary labels are inverted in the pullback adjacency to realize the
forward permutation y ↦ t_j*y on the natural basis. Rotations are involutions. -/
def wideOperator (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) :
    EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
      EuclideanSpace ℝ ((X × K) × (Fin s → D)) := by
  classical
  exact (permutationOperator (liftedRotation (K := K) R ⟨n % s, Nat.mod_lt _ (NeZero.pos s)⟩)).comp
    ((fiberOperator F hF).comp (auxiliaryOperator (fun j => (t j)⁻¹) l h hl))

theorem wideOperator_norm (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) : ‖wideOperator R t l h hl F hF n‖ ≤ 1 := by
  classical
  unfold wideOperator
  have hBA : ‖(fiberOperator (Y := Fin s → D) F hF).comp
      (auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl)‖ ≤ 1 := by
    calc
      _ ≤ ‖fiberOperator (Y := Fin s → D) F hF‖ *
          ‖auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (fiberOperator_norm F hF)
        (auxiliaryOperator_norm _ l h hl) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  calc
    _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (permutationOperator_norm _) hBA (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul _

/-- Eq. (6), forward residual estimate, for the actual finite wide operators.
The only spectral input is the supplied auxiliary graph bound. -/
theorem wide_residual_decay (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (n : ℕ) :
    ‖residual (wideOperator R t l h hl F hF) cloudProjection v n‖ ≤ l^n * ‖v‖ := by
  classical
  let A := auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl
  let P := cloudProjection (X := X × K) (Y := Fin s → D)
  let B := fiberOperator (Y := Fin s → D) F hF
  let U : ℕ → EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
      EuclideanSpace ℝ ((X × K) × (Fin s → D)) := fun i =>
    permutationOperator (liftedRotation (K := K) R ⟨i % s, Nat.mod_lt _ (NeZero.pos s)⟩)
  change ‖residual (fun i => (U i).comp (B.comp A)) P v n‖ ≤ _
  apply residual_decay A P B U l
  · exact cloudProjection_idempotent
  · exact cloudComplement_norm
  · exact fiberOperator_norm F hF
  · intro i
    exact permutationOperator_norm _
  · exact h.1
  · exact auxiliaryOperator_error _ l h hl


end WideEuclideanOperators

section Compatibility
variable {D : Type*} [Group D] {s : ℕ}

/-- Cumulative left translations; their order is chronological, latest first. -/
noncomputable def shift (t : ℕ → Fin s → D) : ℕ → Fin s → D
  | 0 => 1
  | n + 1 => t n * shift t n

/-- Cloud evolution during the first block, before any coordinate is reused. -/
noncomputable def cloudWalk (φ : D ≃ D) (t : ℕ → Fin s → D) (a : Fin s → D) :
    ℕ → Fin s → D
  | 0 => a
  | n + 1 => if h : n < s then
      Function.update (t n * cloudWalk φ t a n) ⟨n, h⟩
        (φ ((t n * cloudWalk φ t a n) ⟨n, h⟩))
    else cloudWalk φ t a n

/-- Earlier rotations do not touch an unread coordinate. -/
theorem unread_coordinate (φ : D ≃ D) (t : ℕ → Fin s → D)
    (a : Fin s → D) (n : ℕ) (j : Fin s) (h : n ≤ j.val) :
    cloudWalk φ t a n j = shift t n j * a j := by
  induction n with
  | zero => simp [cloudWalk, shift]
  | succ n ih =>
    have hns : n < s := by omega
    have hj : j ≠ (⟨n, hns⟩ : Fin s) := by
      intro he
      have := congrArg Fin.val he
      simp only at this
      omega
    simp only [cloudWalk, dif_pos hns, Function.update_of_ne hj, Pi.mul_apply, shift]
    rw [ih (by omega)]
    exact (mul_assoc _ _ _).symm

/-- Label used at each step, after the auxiliary step and before rotation. -/
def emitted (φ : D ≃ D) (t : ℕ → Fin s → D) (a : Fin s → D) (i : Fin s) : D :=
  t i.val i * cloudWalk φ t a i.val i

theorem emitted_formula (φ : D ≃ D) (t : ℕ → Fin s → D)
    (a : Fin s → D) (i : Fin s) :
    emitted φ t a i = shift t (i.val + 1) i * a i := by
  rw [emitted, unread_coordinate φ t a i.val i (le_refl _)]
  simp only [shift, Pi.mul_apply]
  exact (mul_assoc _ _ _).symm

/-- Bijection from initial clouds to the complete sequence of emitted labels.
This is the joint uniformity statement required in JMRW Lemma 4.9. -/
def emittedEquiv (φ : D ≃ D) (t : ℕ → Fin s → D) :
    (Fin s → D) ≃ (Fin s → D) where
  toFun := emitted φ t
  invFun b i := (shift t (i.val + 1) i)⁻¹ * b i
  left_inv a := by funext i; simp [emitted_formula]
  right_inv b := by funext i; simp [emitted_formula]

/-- Exact finite averaging identity, valid for every observable of the full
label sequence, hence also for noncommutative operator products along it. -/
theorem sum_emitted [Fintype D] (φ : D ≃ D) (t : ℕ → Fin s → D)
    {M : Type*} [AddCommMonoid M] (f : (Fin s → D) → M) :
    ∑ a, f (emitted φ t a) = ∑ b, f b :=
  Equiv.sum_comp (emittedEquiv φ t) f

variable {X : Type*}

/-- Actual coupled trajectory, with auxiliary translation then rotation. -/
noncomputable def wideState (R : OuterRotation X D) (t : ℕ → Fin s → D)
    (x : X) (a : Fin s → D) : ℕ → X × (Fin s → D)
  | 0 => (x, a)
  | n + 1 => if h : n < s then wideStep R ⟨n, h⟩ (t n) (wideState R t x a n)
    else wideState R t x a n

/-- The ordinary outer walk, driven by a prescribed sequence of labels. -/
noncomputable def outerState (R : OuterRotation X D) (x : X) (b : Fin s → D) : ℕ → X
  | 0 => x
  | n + 1 => if h : n < s then R.neighbor (outerState R x b n) (b ⟨n, h⟩)
    else outerState R x b n

theorem wideState_cloud (R : OuterRotation X D) (t : ℕ → Fin s → D)
    (x : X) (a : Fin s → D) (n : ℕ) :
    (wideState R t x a n).2 = cloudWalk R.inverse t a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < s
    · simp [wideState, cloudWalk, h, wideStep, rotate, ih]
    · simp [wideState, cloudWalk, h, ih]

theorem wideState_outer (R : OuterRotation X D) (t : ℕ → Fin s → D)
    (x : X) (a : Fin s → D) (n : ℕ) :
    (wideState R t x a n).1 = outerState R x (emitted R.inverse t a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < s
    · simp [wideState, outerState, h, wideStep, rotate, ih, wideState_cloud, emitted]
    · simp [wideState, outerState, h, ih]

/-- Path-level simulation for every observable, including noncommutative
matrix products of all visited vertices. This is stronger than endpoint equality. -/
theorem simulation_sum [Fintype D] (R : OuterRotation X D)
    (t : ℕ → Fin s → D) (x : X) {M : Type*} [AddCommMonoid M]
    (f : (ℕ → X) → M) :
    ∑ a, f (fun n => (wideState R t x a n).1) =
      ∑ b : Fin s → D, f (outerState R x b) := by
  have he : ∀ a n, (wideState R t x a n).1 =
      outerState R x (emitted R.inverse t a) n := wideState_outer R t x
  simp_rw [he]
  exact sum_emitted R.inverse t (fun b => f (outerState R x b))

end Compatibility
end
end FractionalDimension.WideReplacement
