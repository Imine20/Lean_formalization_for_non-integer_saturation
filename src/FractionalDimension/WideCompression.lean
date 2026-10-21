import FractionalDimension.WideReplacement

set_option maxHeartbeats 2000000
namespace FractionalDimension.WideCompression
open scoped BigOperators
open FractionalDimension.WideReplacement
noncomputable section

section Normalization
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- The normalization is by the number of cloud vertices, not auxiliary labels. -/
def cloudScale (Y : Type*) [Fintype Y] : ℝ := Real.sqrt (Fintype.card Y : ℝ)

theorem cloudScale_pos : 0 < cloudScale Y := by
  apply Real.sqrt_pos.2
  exact_mod_cast Fintype.card_pos

theorem cloudScale_sq : cloudScale Y ^ 2 = (Fintype.card Y : ℝ) :=
  Real.sq_sqrt (by positivity)

/-- Normalized constant-cloud embedding, with its full Euclidean norm. -/
def embedLinear : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (X × Y) where
  toFun v := WithLp.toLp 2 (fun p => (cloudScale Y)⁻¹ * v p.1)
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]

theorem embed_norm (v : EuclideanSpace ℝ X) : ‖embedLinear (Y := Y) v‖ = ‖v‖ := by
  have hc := cloudScale_sq (Y := Y)
  have hn : cloudScale Y ≠ 0 := ne_of_gt cloudScale_pos
  have hs : ‖embedLinear (Y := Y) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euclidean_energy]
    change (∑ x, ∑ _y : Y, ((cloudScale Y)⁻¹ * v x)^2) = ‖v‖^2
    simp only [mul_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro x _
    rw [Real.norm_eq_abs, sq_abs, ← hc]
    field_simp
  nlinarith [norm_nonneg (embedLinear (Y := Y) v), norm_nonneg v]

def embed : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ (X × Y) :=
  embedLinear.mkContinuous 1 (fun v => by simp [embed_norm])

@[simp] theorem embed_apply (v : EuclideanSpace ℝ X) (p : X × Y) :
    embed v p = (cloudScale Y)⁻¹ * v p.1 := rfl

@[simp] theorem embed_isometry (v : EuclideanSpace ℝ X) : ‖embed (Y := Y) v‖ = ‖v‖ :=
  embed_norm v

/-- Endpoint extraction, including the inverse Euclidean normalization. -/
def extractLinear : EuclideanSpace ℝ (X × Y) →ₗ[ℝ] EuclideanSpace ℝ X where
  toFun v := WithLp.toLp 2 (fun x => (cloudScale Y)⁻¹ * ∑ y, v (x,y))
  map_add' _ _ := by ext x; simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by ext x; simp [← Finset.mul_sum, mul_left_comm]

theorem embed_extractLinear (v : EuclideanSpace ℝ (X × Y)) :
    embed (extractLinear v) = cloudProjection v := by
  ext p
  change (cloudScale Y)⁻¹ * ((cloudScale Y)⁻¹ * ∑ y, v (p.1,y)) =
    (Fintype.card Y : ℝ)⁻¹ * ∑ y, v (p.1,y)
  rw [← cloudScale_sq (Y := Y)]
  ring

theorem extractLinear_norm_le (v : EuclideanSpace ℝ (X × Y)) :
    ‖extractLinear v‖ ≤ ‖v‖ := by
  rw [← embed_isometry (Y := Y), embed_extractLinear]
  exact cloudLinear_norm_le v

def extract : EuclideanSpace ℝ (X × Y) →L[ℝ] EuclideanSpace ℝ X :=
  extractLinear.mkContinuous 1 (fun v => by simpa using extractLinear_norm_le v)

@[simp] theorem extract_apply (v : EuclideanSpace ℝ (X × Y)) (x : X) :
    extract v x = (cloudScale Y)⁻¹ * ∑ y, v (x,y) := rfl

/-- Both endpoint maps recover precisely the original cloud projection. -/
theorem embed_extract : (embed (X := X) (Y := Y)).comp extract = cloudProjection := by
  ext v p
  exact congrArg (fun w : EuclideanSpace ℝ (X × Y) => w p) (embed_extractLinear v)

theorem extract_embed : (extract (X := X) (Y := Y)).comp embed =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ X) := by
  ext v x
  simp only [ContinuousLinearMap.comp_apply, extract_apply, embed_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ContinuousLinearMap.id_apply]
  rw [← cloudScale_sq (Y := Y)]
  have hn : cloudScale Y ≠ 0 := ne_of_gt cloudScale_pos
  field_simp

theorem extract_norm : ‖extract (X := X) (Y := Y)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖extractLinear v‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact extractLinear_norm_le v

end Normalization

section OneStep
variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]

/-- Uniform cloud averaging at a coordinate has exactly the label measure. -/
theorem mean_eval {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]
    (i : I) (f : B → ℝ) :
    (Fintype.card (I → B) : ℝ)⁻¹ * ∑ a : I → B, f (a i) =
      (Fintype.card B : ℝ)⁻¹ * ∑ d, f d := by
  classical
  let e := Equiv.funSplitAt i B
  have hs : (∑ a : I → B, f (a i)) =
      (Fintype.card ({j : I // j ≠ i} → B) : ℝ) * ∑ d, f d := by
    have hh := Equiv.sum_comp e (fun p => f p.1)
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hh
    rw [Finset.mul_sum]
    exact hh
  have hc : Fintype.card (I → B) = Fintype.card B *
      Fintype.card ({j : I // j ≠ i} → B) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hs, hc, Nat.cast_mul]
  have hn : (Fintype.card ({j : I // j ≠ i} → B) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The auxiliary graph fixes the normalized constant-cloud embedding exactly. -/
theorem auxiliary_embed (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) :
    (auxiliaryOperator (X := X × K) (fun j => (t j)⁻¹) l h hl).comp embed = embed := by
  ext v p
  change (Fintype.card J : ℝ)⁻¹ *
      (∑ _j : J, (cloudScale (Fin s → D))⁻¹ * v p.1) =
      (cloudScale (Fin s → D))⁻¹ * v p.1
  simp [Fintype.card_ne_zero]

/-- Concrete one-step compression with both normalized endpoints. The sum is
on occurrences D, even if several labels give the same outer neighbor. -/
theorem compressed_step_apply (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ) (v : EuclideanSpace ℝ (X × K)) (x : X) (k : K) :
    extract (wideOperator R t l h hl F hF n (embed v)) (x,k) =
      (Fintype.card D : ℝ)⁻¹ * ∑ d : D,
        F (R.neighbor x d) (WithLp.toLp 2 (fun k => v (R.neighbor x d,k))) k := by
  classical
  have ha := congrArg (fun T => T v) (auxiliary_embed (X := X) (K := K) t l h hl)
  simp only [ContinuousLinearMap.comp_apply] at ha
  unfold wideOperator
  simp only [ContinuousLinearMap.comp_apply, ha, extract_apply]
  let i : Fin s := ⟨n % s, Nat.mod_lt _ (NeZero.pos s)⟩
  have he (a : Fin s → D) :
      (permutationOperator (liftedRotation (K := K) R i)
        (fiberOperator F hF (embed v))) ((x,k),a) =
      (cloudScale (Fin s → D))⁻¹ *
        F (R.neighbor x (a i)) (WithLp.toLp 2 (fun k => v (R.neighbor x (a i),k))) k := by
    change F (R.neighbor x (a i))
      (WithLp.toLp 2 (fun k => (cloudScale (Fin s → D))⁻¹ * v (R.neighbor x (a i),k))) k = _
    rw [show WithLp.toLp 2 (fun k => (cloudScale (Fin s → D))⁻¹ * v (R.neighbor x (a i),k)) =
      (cloudScale (Fin s → D))⁻¹ • WithLp.toLp 2 (fun k => v (R.neighbor x (a i),k)) from rfl,
      map_smul]
    rfl
  change (cloudScale (Fin s → D))⁻¹ *
      (∑ a, (permutationOperator (liftedRotation (K := K) R i)
        (fiberOperator F hF (embed v))) ((x,k),a)) = _
  simp_rw [he]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hc : (cloudScale (Fin s → D))⁻¹ * (cloudScale (Fin s → D))⁻¹ =
      (Fintype.card (Fin s → D) : ℝ)⁻¹ := by
    rw [← cloudScale_sq (Y := Fin s → D)]
    ring
  rw [hc]
  exact mean_eval i (fun d : D => F (R.neighbor x d)
    (WithLp.toLp 2 (fun k => v (R.neighbor x d,k))) k)

end OneStep

section SubintervalSimulation
variable {D X : Type*} [Group D] {s : ℕ}

/-- Reorder cloud coordinates. This preserves every occurrence separately. -/
def reindexCloud (e : Fin s ≃ Fin s) : (Fin s → D) ≃ (Fin s → D) :=
  Equiv.arrowCongr e (Equiv.refl D)

/-- A coordinate schedule without reuse, allowing any subinterval of a block. -/
noncomputable def scheduledState (e : Fin s ≃ Fin s) (R : OuterRotation X D)
    (t : ℕ → Fin s → D) (x : X) (a : Fin s → D) : ℕ → X × (Fin s → D)
  | 0 => (x,a)
  | n + 1 => if h : n < s then
      wideStep R (e ⟨n,h⟩) (t n) (scheduledState e R t x a n)
    else scheduledState e R t x a n

theorem scheduledState_reindex (e : Fin s ≃ Fin s) (R : OuterRotation X D)
    (t : ℕ → Fin s → D) (x : X) (a : Fin s → D) (n : ℕ) :
    scheduledState e R t x a n =
      ((wideState R (fun n j => t n (e j)) x (fun j => a (e j)) n).1,
       fun j => (wideState R (fun n j => t n (e j)) x (fun j => a (e j)) n).2 (e.symm j)) := by
  classical
  induction n with
  | zero => simp [scheduledState, wideState]
  | succ n ih =>
    by_cases h : n < s
    · rw [scheduledState, dif_pos h, ih, wideState, dif_pos h]
      apply Prod.ext
      · simp [wideStep, rotate]
      · funext j
        by_cases hj : j = e ⟨n,h⟩
        · subst j
          simp [wideStep, rotate]
        · have he : e.symm j ≠ (⟨n,h⟩ : Fin s) := by
            intro hh
            apply hj
            exact (e.apply_symm_apply j).symm.trans (congrArg e hh)
          simp [wideStep, rotate, Function.update_of_ne hj, Function.update_of_ne he]
    · simp [scheduledState, wideState, h, ih]

/-- Joint occurrence-label simulation is unchanged by an arbitrary coordinate
schedule. In particular this covers intervals starting away from zero. -/
theorem scheduled_simulation_sum [Fintype D] (e : Fin s ≃ Fin s)
    (R : OuterRotation X D) (t : ℕ → Fin s → D) (x : X)
    {M : Type*} [AddCommMonoid M] (f : (ℕ → X) → M) :
    ∑ a, f (fun n => (scheduledState e R t x a n).1) =
      ∑ b : Fin s → D, f (outerState R x b) := by
  simp_rw [scheduledState_reindex]
  have he : (∑ a : Fin s → D,
      f (fun n => (wideState R (fun n j => t n (e j)) x (fun j => a (e j)) n).1)) =
      ∑ a : Fin s → D, f (fun n => (wideState R (fun n j => t n (e j)) x a n).1) := by
    exact Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl D))
      (fun a : Fin s → D => f (fun n => (wideState R (fun n j => t n (e j)) x a n).1))
  rw [he]
  exact simulation_sum R _ x f

/-- Cyclic coordinate schedule; no coordinate repeats in a block. -/
def intervalSchedule [NeZero s] (r : ℕ) : Fin s ≃ Fin s :=
  Equiv.addRight (⟨r % s, Nat.mod_lt _ (NeZero.pos s)⟩ : Fin s)

theorem intervalSchedule_apply [NeZero s] (r n : ℕ) (hn : n < s)
    (h : r + n < s) :
    (intervalSchedule (s := s) r ⟨n,hn⟩).val = r + n := by
  have hr : r < s := by omega
  simp [intervalSchedule, Fin.val_add, Nat.mod_eq_of_lt hr,
    Nat.add_comm, Nat.mod_eq_of_lt h]

/-- Consecutive coordinates starting at r, before the end of the block. -/
noncomputable def intervalState [NeZero s] (r : ℕ) (R : OuterRotation X D)
    (t : ℕ → Fin s → D) (x : X) (a : Fin s → D) : ℕ → X × (Fin s → D)
  | 0 => (x,a)
  | n + 1 => if h : r + n < s then
      wideStep R ⟨r+n,h⟩ (t n) (intervalState r R t x a n)
    else intervalState r R t x a n

theorem intervalState_scheduled [NeZero s] (r : ℕ) (R : OuterRotation X D)
    (t : ℕ → Fin s → D) (x : X) (a : Fin s → D) (n : ℕ) (h : r+n ≤ s) :
    intervalState r R t x a n = scheduledState (intervalSchedule r) R t x a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < s := by omega
    have hrn : r+n < s := by omega
    have he : intervalSchedule r (⟨n,hn⟩ : Fin s) = ⟨r+n,hrn⟩ :=
      Fin.ext (intervalSchedule_apply r n hn hrn)
    simp only [intervalState, dif_pos hrn, scheduledState, dif_pos hn, he]
    rw [ih (by omega)]

/-- Exact subinterval simulation for every observable of the first n+1 outer
vertices. This is valid for noncommuting matrix products and repeated neighbors. -/
theorem interval_simulation_sum [Fintype D] [NeZero s] (r n : ℕ)
    (hn : r+n ≤ s) (R : OuterRotation X D) (t : ℕ → Fin s → D) (x : X)
    {M : Type*} [AddCommMonoid M] (f : (Fin (n+1) → X) → M) :
    ∑ a, f (fun j => (intervalState r R t x a j.val).1) =
      ∑ b : Fin s → D, f (fun j => outerState R x b j.val) := by
  have he : ∀ a, (fun j : Fin (n+1) => (intervalState r R t x a j.val).1) =
      (fun j => (scheduledState (intervalSchedule r) R t x a j.val).1) := by
    intro a
    funext j
    rw [intervalState_scheduled r R t x a j.val (by omega)]
  simp_rw [he]
  exact scheduled_simulation_sum (intervalSchedule r) R t x
    (fun path => f (fun j => path j.val))

end SubintervalSimulation
end
end FractionalDimension.WideCompression
