import FractionalDimension.WideWordOccurrences
namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement WideCompression
noncomputable section
variable {X D J K : Type*} [Fintype X] [Nonempty X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- The output-to-input path map of one deterministic occurrence. -/
def predecessor (R : OuterRotation X D) (t : J → Fin s → D) (i : ℕ) (j : J)
    (z : X × (Fin s → D)) : X × (Fin s → D) :=
  let q := rotate R ⟨i % s, Nat.mod_lt _ (NeZero.pos s)⟩ z
  (q.1, (t j)⁻¹ * q.2)

/-- The same path map is a genuine bijection, not a transition count assumption. -/
def predecessorEquiv (R : OuterRotation X D) (t : J → Fin s → D) (i : ℕ) (j : J) :
    (X × (Fin s → D)) ≃ (X × (Fin s → D)) :=
  (rotationEquiv R ⟨i % s, Nat.mod_lt _ (NeZero.pos s)⟩).trans
    ((Equiv.refl X).prodCongr (Equiv.mulLeft ((t j)⁻¹)))

@[simp] theorem predecessorEquiv_apply (R : OuterRotation X D) (t : J → Fin s → D)
    (i : ℕ) (j : J) (z : X × (Fin s → D)) :
    predecessorEquiv R t i j z = predecessor R t i j z := rfl

/-- Exact fiber order read along the output-to-input path. There are N fibers. -/
def selected (R : OuterRotation X D) (t : J → Fin s → D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) (r : ℕ) :
    (N : ℕ) → Labels J N → (X × (Fin s → D)) →
      EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  := Nat.rec (motive := fun n => Labels J n → (X × (Fin s → D)) →
      EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (fun _ _ => ContinuousLinearMap.id ℝ _)
    (fun n prev w z =>
      let q := predecessor R t (r+n) w.1 z
      (F q.1).comp (prev w.2 q))

/-- Pointwise deterministic operator/path identity, before endpoint averaging. -/
theorem ordered_constant (R : OuterRotation X D) (t : J → Fin s → D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r N : ℕ) (w : Labels J N)
    (v : EuclideanSpace ℝ K) (z : X × (Fin s → D)) (k : K) :
    ordered (step R t F hF) r N w
      (WithLp.toLp 2 (fun p : ((X × K) × (Fin s → D)) => v p.1.2)) ((z.1,k),z.2) =
      selected R t F r N w z v k := by
  induction N generalizing z k with
  | zero => rfl
  | succ n ih =>
    change F (predecessor R t (r+n) w.1 z).1
      (WithLp.toLp 2 (fun k' =>
        ordered (step R t F hF) r n w.2
          (WithLp.toLp 2 (fun p : ((X × K) × (Fin s → D)) => v p.1.2))
          (((predecessor R t (r+n) w.1 z).1,k'),
            (predecessor R t (r+n) w.1 z).2))) k = _
    have he : (WithLp.toLp 2 (fun k' =>
        ordered (step R t F hF) r n w.2
          (WithLp.toLp 2 (fun p : ((X × K) × (Fin s → D)) => v p.1.2))
          (((predecessor R t (r+n) w.1 z).1,k'),
            (predecessor R t (r+n) w.1 z).2))) =
        selected R t F r n w.2 (predecessor R t (r+n) w.1 z) v := by
      ext k'
      exact ih _ _ _
    rw [he]
    rfl

/-- Reassociate the representation coordinate and all endpoint state coordinates. -/
def endpointEquiv : (K × (X × (Fin s → D))) ≃ ((X × K) × (Fin s → D)) where
  toFun p := ((p.2.1,p.1),p.2.2)
  invFun p := (p.1.2,(p.1.1,p.2))
  left_inv _ := rfl
  right_inv _ := rfl

def endpointReindex := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
  (endpointEquiv (X := X) (D := D) (K := K) (s := s))

def endpointEmbed : EuclideanSpace ℝ K →L[ℝ]
    EuclideanSpace ℝ ((X × K) × (Fin s → D)) :=
  endpointReindex.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (embed (Y := X × (Fin s → D)))

def endpointExtract : EuclideanSpace ℝ ((X × K) × (Fin s → D)) →L[ℝ]
    EuclideanSpace ℝ K :=
  (extract (Y := X × (Fin s → D))).comp
    endpointReindex.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem endpointEmbed_apply (v : EuclideanSpace ℝ K)
    (p : ((X × K) × (Fin s → D))) :
    endpointEmbed v p = (cloudScale (X × (Fin s → D)))⁻¹ * v p.1.2 := rfl

@[simp] theorem endpointEmbed_norm (v : EuclideanSpace ℝ K) :
    ‖endpointEmbed (X := X) (D := D) (s := s) v‖ = ‖v‖ := by
  change ‖endpointReindex (embed v)‖ = _
  rw [LinearIsometryEquiv.norm_map, embed_isometry]

@[simp] theorem endpointExtract_apply (v : EuclideanSpace ℝ ((X × K) × (Fin s → D)))
    (k : K) : endpointExtract v k = (cloudScale (X × (Fin s → D)))⁻¹ *
      ∑ z : X × (Fin s → D), v ((z.1,k),z.2) := rfl

theorem endpointExtract_norm :
    ‖endpointExtract (X := X) (D := D) (K := K) (s := s)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖extract (endpointReindex.symm v)‖ ≤ 1 * ‖v‖
  simpa only [extract, LinearMap.mkContinuous_apply, LinearIsometryEquiv.norm_map, one_mul] using
    (extractLinear_norm_le (endpointReindex.symm v))
/-- N transitions and the additional final fiber: exactly N+1 fibers. -/
def selectedAverage (R : OuterRotation X D) (t : J → Fin s → D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) (r N : ℕ) :
    EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K :=
  ((Fintype.card (X × (Fin s → D)) : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ ^ N) •
    ∑ z : X × (Fin s → D), ∑ w : Labels J N,
      (F z.1).comp (selected R t F r N w z)

theorem ordered_embed (R : OuterRotation X D) (t : J → Fin s → D)
    (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r N : ℕ) (w : Labels J N)
    (v : EuclideanSpace ℝ K) (z : X × (Fin s → D)) (k : K) :
    ordered (step R t F hF) r N w (endpointEmbed v) ((z.1,k),z.2) =
      (cloudScale (X × (Fin s → D)))⁻¹ * selected R t F r N w z v k := by
  have he : endpointEmbed (X := X) (D := D) (s := s) v =
      (cloudScale (X × (Fin s → D)))⁻¹ •
        (WithLp.toLp 2 (fun p : ((X × K) × (Fin s → D)) => v p.1.2)) := by
    ext p
    rfl
  rw [he, map_smul, PiLp.smul_apply, ordered_constant]
  rfl

/-- Actual endpoint identification over all occurrence paths, with both square-root
normalizations and the final fiber present. -/
theorem selectedAverage_eq_operator (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r N : ℕ) :
    selectedAverage R t F r N = endpointExtract.comp
      ((fiberOperator F hF).comp
        ((evolve (wideOperator R t l h hl F hF) r N).comp endpointEmbed)) := by
  rw [actual_evolve_occurrences]
  ext v k
  simp only [ContinuousLinearMap.comp_apply, endpointExtract_apply]
  change _ = (cloudScale (X × (Fin s → D)))⁻¹ *
    ∑ z : X × (Fin s → D), F z.1
      (WithLp.toLp 2 (fun k' =>
        (((Fintype.card J : ℝ)⁻¹ ^ N) •
          ∑ w : Labels J N, ordered (step R t F hF) r N w)
            (endpointEmbed v) ((z.1,k'),z.2))) k
  have hz (z : X × (Fin s → D)) :
      (WithLp.toLp 2 (fun k' =>
        (((Fintype.card J : ℝ)⁻¹ ^ N) •
          ∑ w : Labels J N, ordered (step R t F hF) r N w)
            (endpointEmbed v) ((z.1,k'),z.2))) =
      ((Fintype.card J : ℝ)⁻¹ ^ N * (cloudScale (X × (Fin s → D)))⁻¹) •
        ∑ w : Labels J N, selected R t F r N w z v := by
    ext k'
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      PiLp.smul_apply, euclidean_sum_apply, ordered_embed]
    change (Fintype.card J : ℝ)⁻¹ ^ N * (∑ w : Labels J N,
      (cloudScale (X × (Fin s → D)))⁻¹ * selected R t F r N w z v k') = _
    simp only [smul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [hz, map_smul, map_sum, PiLp.smul_apply, euclidean_sum_apply]
  simp only [selectedAverage, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.smul_apply, euclidean_sum_apply]
  simp only [smul_eq_mul, ← Finset.mul_sum]
  have hc : (cloudScale (X × (Fin s → D)))⁻¹ *
      (cloudScale (X × (Fin s → D)))⁻¹ =
      (Fintype.card (X × (Fin s → D)) : ℝ)⁻¹ := by
    rw [← cloudScale_sq (Y := X × (Fin s → D))]
    ring
  rw [← hc]
  ring

/-- Normalized endpoints and the extra fiber cost no norm factor. -/
theorem selectedAverage_norm_le (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (r N : ℕ) :
    ‖selectedAverage R t F r N‖ ≤ ‖evolve (wideOperator R t l h hl F hF) r N‖ := by
  rw [selectedAverage_eq_operator R t l h hl F hF]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖endpointExtract (fiberOperator F hF
    (evolve (wideOperator R t l h hl F hF) r N (endpointEmbed v)))‖ ≤ _
  calc
    _ ≤ ‖fiberOperator F hF
        (evolve (wideOperator R t l h hl F hF) r N (endpointEmbed v))‖ := by
      simpa using (ContinuousLinearMap.le_opNorm
        (endpointExtract (X := X) (D := D) (K := K) (s := s))
        (fiberOperator F hF (evolve (wideOperator R t l h hl F hF) r N (endpointEmbed v)))).trans
        (mul_le_mul_of_nonneg_right endpointExtract_norm (norm_nonneg _))
    _ ≤ ‖evolve (wideOperator R t l h hl F hF) r N (endpointEmbed v)‖ :=
      fiber_norm_le F hF _
    _ ≤ ‖evolve (wideOperator R t l h hl F hF) r N‖ * ‖endpointEmbed v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [endpointEmbed_norm]


variable [Nonempty K]
theorem selected_repeated_blocks (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (lX b : ℝ) (hlX : 0 ≤ lX) (hb : 0 ≤ b)
    (herror : ‖baseAdjacency (K := K) R - baseProjection (X := X) (K := K)‖ ≤ lX)
    (hbias : ‖((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp
      (baseProjection (X := X) (K := K))‖ ≤ b)
    (hparam : b+2*lX ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    ‖selectedAverage R t F 0 N‖ ≤
      (l^s + (s : ℝ)*l^(s-1) + (s : ℝ)^2*l^(s-3))^(N/s) := by
  exact (selectedAverage_norm_le R t l h hl F hF 0 N).trans
    (WideFiniteBlock.actual_repeated_blocks R t l h hl F hF lX b hlX hb herror hbias hparam hs N)

end
end FractionalDimension.WideWordOccurrences
