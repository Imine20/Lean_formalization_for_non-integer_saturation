import FractionalDimension.WideCompression

set_option maxHeartbeats 2000000
namespace FractionalDimension.WideCompression
open scoped BigOperators
open FractionalDimension.WideReplacement
noncomputable section

variable {X D J K : Type*} [Fintype X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Independence of a cloud occurrence coordinate, including all fiber entries. -/
def IndependentAt (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (i : Fin s) : Prop :=
  ∀ xk a d, v (xk, Function.update a i d) = v (xk,a)

theorem independent_embed (v : EuclideanSpace ℝ (X × K)) (i : Fin s) :
    IndependentAt (D := D) (embed v) i := by
  intro xk a d
  rfl

theorem independent_auxiliary (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (i : Fin s)
    (hv : IndependentAt v i) :
    IndependentAt (auxiliaryOperator (fun j => (t j)⁻¹) l h hl v) i := by
  classical
  intro xk a d
  change (Fintype.card J : ℝ)⁻¹ * (∑ j, v (xk, (t j)⁻¹ * Function.update a i d)) =
    (Fintype.card J : ℝ)⁻¹ * ∑ j, v (xk, (t j)⁻¹ * a)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he : (t j)⁻¹ * Function.update a i d =
      Function.update ((t j)⁻¹ * a) i ((t j i)⁻¹ * d) := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [Function.update_of_ne hk]
  rw [he, hv]

theorem independent_fiber (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (v : EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (i : Fin s) (hv : IndependentAt v i) : IndependentAt (fiberOperator F hF v) i := by
  intro xk a d
  change F xk.1 (WithLp.toLp 2 (fun k => v ((xk.1,k), Function.update a i d))) xk.2 = _
  have he : WithLp.toLp 2 (fun k => v ((xk.1,k), Function.update a i d)) =
      (WithLp.toLp 2 (fun k => v ((xk.1,k),a)) : EuclideanSpace ℝ K) := by
    ext k
    exact hv _ _ _
  rw [he]
  rfl

theorem independent_rotation (R : OuterRotation X D) (i j : Fin s) (hij : i ≠ j)
    (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (hv : IndependentAt v i) :
    IndependentAt (permutationOperator (liftedRotation (K := K) R j) v) i := by
  classical
  intro xk a d
  have hji : j ≠ i := Ne.symm hij
  change v ((R.neighbor xk.1 ((Function.update a i d) j), xk.2),
      Function.update (Function.update a i d) j (R.inverse ((Function.update a i d) j))) =
    v ((R.neighbor xk.1 (a j), xk.2), Function.update a j (R.inverse (a j)))
  rw [Function.update_of_ne hji d a]
  rw [Function.update_comm hij]
  exact hv _ _ _

/-- Every coordinate not yet read remains independent after the actual ordered
wide factors, including their auxiliary inverse-label averages. -/
theorem independent_evolve (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (v : EuclideanSpace ℝ (X × K)) (r n : ℕ)
    (i : Fin s) (hi : r+n ≤ i.val) :
    IndependentAt (evolve (wideOperator R t l h hl F hF) r n (embed v)) i := by
  classical
  induction n with
  | zero => exact independent_embed v i
  | succ n ih =>
    have hns : r+n < s := by omega
    have hne : i ≠ (⟨(r+n)%s, Nat.mod_lt _ (NeZero.pos s)⟩ : Fin s) := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Nat.mod_eq_of_lt hns] at hh
      omega
    change IndependentAt
      (permutationOperator (liftedRotation (K := K) R ⟨(r+n)%s, Nat.mod_lt _ (NeZero.pos s)⟩)
        (fiberOperator F hF (auxiliaryOperator (fun j => (t j)⁻¹) l h hl
          (evolve (wideOperator R t l h hl F hF) r n (embed v))))) i
    exact independent_rotation R _ _ hne _
      (independent_fiber F hF _ i (independent_auxiliary t l h hl _ i (ih (by omega))))

/-- Reuse the frozen occurrence-label simulation for a prescribed translation.
This is the full-label bijection, not a vertex-path counting assertion. -/
theorem sum_translate_via_emitted (g : Fin s → D) (f : (Fin s → D) → ℝ) :
    (∑ a : Fin s → D, f (g*a)) = ∑ a : Fin s → D, f a := by
  let t : ℕ → Fin s → D := fun n => if n = 0 then g else 1
  have hs (n : ℕ) : shift t (n+1) = g := by
    induction n with
    | zero => simp [shift, t]
    | succ n ih =>
      change t (n+1) * shift t (n+1) = g
      rw [ih]
      simp [t]
  have he (a : Fin s → D) : emitted (Equiv.refl D) t a = g*a := by
    funext i
    rw [emitted_formula, hs]
    rfl
  have h := sum_emitted (Equiv.refl D) t f
  simpa only [he] using h

/-- Conditional averaging over a fresh occurrence coordinate. The proof uses
actual bijections of clouds and labels, so multiplicities are preserved. -/
theorem coordinate_sum (i : Fin s) (f : D → (Fin s → D) → ℝ)
    (hf : ∀ d a c, f d (Function.update a i c) = f d a) :
    (∑ a : Fin s → D, f (a i) a) =
      (Fintype.card D : ℝ)⁻¹ * ∑ d : D, ∑ a : Fin s → D, f d a := by
  classical
  have hd (d : D) : (∑ a : Fin s → D, f (d * a i) a) =
      ∑ a : Fin s → D, f (a i) a := by
    let g : Fin s → D := Function.update 1 i d
    have he (a : Fin s → D) : g * a = Function.update a i (d * a i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [g]
      · simp [g, Function.update_of_ne hj]
    calc
      _ = ∑ a : Fin s → D, f ((g*a) i) (g*a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [he]
        simp only [Function.update_self]
        rw [hf]
      _ = _ := sum_translate_via_emitted g (fun a => f (a i) a)
  have ht : (∑ d : D, ∑ a : Fin s → D, f d a) =
      (Fintype.card D : ℝ) * ∑ a : Fin s → D, f (a i) a := by
    calc
      _ = ∑ a : Fin s → D, ∑ d : D, f d a := Finset.sum_comm
      _ = ∑ a : Fin s → D, ∑ d : D, f (d * a i) a := by
        apply Finset.sum_congr rfl
        intro a _
        exact (Equiv.sum_comp (Equiv.mulRight (a i)) (fun d => f d a)).symm
      _ = ∑ d : D, ∑ a : Fin s → D, f (d * a i) a := Finset.sum_comm
      _ = _ := by simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ht]
  have hn : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Actual pullback rotation followed by cloud extraction equals occurrence
averaging whenever the rotated coordinate has not yet been read. -/
theorem extract_rotation_fresh (R : OuterRotation X D) (i : Fin s)
    (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (hv : IndependentAt v i)
    (x : X) (k : K) :
    extract (permutationOperator (liftedRotation (K := K) R i) v) (x,k) =
      (Fintype.card D : ℝ)⁻¹ * ∑ d : D, extract v (R.neighbor x d,k) := by
  change (cloudScale (Fin s → D))⁻¹ *
      (∑ a : Fin s → D, v ((R.neighbor x (a i),k), Function.update a i (R.inverse (a i)))) = _
  simp only [hv _ _ _]
  rw [coordinate_sum i (fun d a => v ((R.neighbor x d,k),a)) (fun d a c => hv _ _ _)]
  simp only [extract_apply]
  rw [← Finset.mul_sum]
  ring

theorem extract_auxiliary (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) :
    extract (auxiliaryOperator (fun j => (t j)⁻¹) l h hl v) = extract v := by
  ext xk
  change (cloudScale (Fin s → D))⁻¹ * (∑ a : Fin s → D,
    (Fintype.card J : ℝ)⁻¹ * ∑ j : J, v (xk,(t j)⁻¹ * a)) = _
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he (j : J) : (∑ a : Fin s → D, v (xk,(t j)⁻¹ * a)) = ∑ a : Fin s → D, v (xk,a) :=
    Equiv.sum_comp (Equiv.mulLeft ((t j)⁻¹)) (fun a => v (xk,a))
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ = (cloudScale (Fin s → D))⁻¹ * ∑ a : Fin s → D, v (xk,a)
  field_simp

theorem extract_fiber (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (v : EuclideanSpace ℝ ((X × K) × (Fin s → D))) (x : X) (k : K) :
    extract (fiberOperator F hF v) (x,k) =
      F x (WithLp.toLp 2 (fun k => extract v (x,k))) k := by
  have he : (WithLp.toLp 2 (fun k => extract v (x,k)) : EuclideanSpace ℝ K) =
      (cloudScale (Fin s → D))⁻¹ • ∑ a : Fin s → D,
        (WithLp.toLp 2 (fun k => v ((x,k),a)) : EuclideanSpace ℝ K) := by
    ext k
    simp [extract_apply]
  rw [he, map_smul, map_sum]
  change (cloudScale (Fin s → D))⁻¹ *
      (∑ a : Fin s → D, F x (WithLp.toLp 2 (fun k => v ((x,k),a))) k) = _
  simp

/-- The genuine normalized base averaging/fiber product, on outer vertices and
representation coordinates only. -/
def baseLinear (R : OuterRotation X D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) :
    EuclideanSpace ℝ (X × K) →ₗ[ℝ] EuclideanSpace ℝ (X × K) where
  toFun v := WithLp.toLp 2 (fun p => (Fintype.card D : ℝ)⁻¹ * ∑ d : D,
    F (R.neighbor p.1 d) (WithLp.toLp 2 (fun k => v (R.neighbor p.1 d,k))) p.2)
  map_add' v w := by
    ext p
    change (Fintype.card D : ℝ)⁻¹ * (∑ d, F (R.neighbor p.1 d)
      (WithLp.toLp 2 (fun k => v (R.neighbor p.1 d,k)) +
       WithLp.toLp 2 (fun k => w (R.neighbor p.1 d,k))) p.2) = _
    simp [map_add, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext p
    change (Fintype.card D : ℝ)⁻¹ * (∑ d, F (R.neighbor p.1 d)
      (c • WithLp.toLp 2 (fun k => v (R.neighbor p.1 d,k))) p.2) = _
    simp [map_smul, ← Finset.mul_sum, mul_left_comm]

def baseOperator (R : OuterRotation X D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) :
    EuclideanSpace ℝ (X × K) →L[ℝ] EuclideanSpace ℝ (X × K) :=
  (baseLinear R F).toContinuousLinearMap

@[simp] theorem baseOperator_apply (R : OuterRotation X D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (v : EuclideanSpace ℝ (X × K)) (p : X × K) :
    baseOperator R F v p = (Fintype.card D : ℝ)⁻¹ * ∑ d : D,
      F (R.neighbor p.1 d) (WithLp.toLp 2 (fun k => v (R.neighbor p.1 d,k))) p.2 := rfl

/-- Conditional-averaging bridge for an actual wide step on an unread coordinate. -/
theorem extract_step_fresh (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (n : ℕ)
    (v : EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (hv : IndependentAt v ⟨n%s, Nat.mod_lt _ (NeZero.pos s)⟩) :
    extract (wideOperator R t l h hl F hF n v) = baseOperator R F (extract v) := by
  classical
  ext p
  rcases p with ⟨x,k⟩
  unfold wideOperator
  simp only [ContinuousLinearMap.comp_apply]
  rw [extract_rotation_fresh R _ _ (independent_fiber F hF _ _
    (independent_auxiliary t l h hl v _ hv))]
  simp only [extract_fiber, extract_auxiliary, baseOperator_apply]

/-- The indispensable compression identity for EVERY subinterval of the first
block. The induction uses the same fresh-coordinate occurrence bijections as
interval_simulation_sum, now on the actual continuous linear maps. -/
theorem compressed_subinterval (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r n : ℕ) (hn : r+n ≤ s) :
    (extract.comp (evolve (wideOperator R t l h hl F hF) r n)).comp embed =
      (baseOperator R F)^n := by
  classical
  induction n with
  | zero => simpa only [evolve, ContinuousLinearMap.comp_id, pow_zero, ContinuousLinearMap.one_def] using
      (extract_embed (X := X × K) (Y := Fin s → D))
  | succ n ih =>
    apply ContinuousLinearMap.ext
    intro v
    change extract (wideOperator R t l h hl F hF (r+n)
      (evolve (wideOperator R t l h hl F hF) r n (embed v))) = _
    have hns : r+n < s := by omega
    rw [extract_step_fresh R t l h hl F hF _ _
      (independent_evolve R t l h hl F hF v r n
        ⟨(r+n)%s, Nat.mod_lt _ (NeZero.pos s)⟩ (by simp [Nat.mod_eq_of_lt hns]))]
    have hh := congrArg (fun T : EuclideanSpace ℝ (X × K) →L[ℝ] _ => T v) (ih (by omega))
    simp only [ContinuousLinearMap.comp_apply] at hh
    rw [hh, pow_succ']
    rfl

/-- Compression with BOTH full-space projections and normalized endpoint maps. -/
theorem projected_subinterval (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r n : ℕ) (hn : r+n ≤ s) :
    (cloudProjection.comp (evolve (wideOperator R t l h hl F hF) r n)).comp cloudProjection =
      (embed.comp ((baseOperator R F)^n)).comp extract := by
  have hh := compressed_subinterval R t l h hl F hF r n hn
  rw [← embed_extract]
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun T : EuclideanSpace ℝ (X × K) →L[ℝ] _ => T (extract v)) hh
  simp only [ContinuousLinearMap.comp_apply] at he ⊢
  rw [he]

end
end FractionalDimension.WideCompression
