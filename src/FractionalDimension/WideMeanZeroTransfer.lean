import FractionalDimension.WideMeanZero

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.WideMeanZero
open scoped BigOperators
open WideReplacement WideCompression WideWordOccurrences CongruenceExpanders
noncomputable section
variable {G X D J : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X]
  [Group D] [Fintype D] [Fintype J] [Nonempty J] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

theorem selected_inclusion (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G)
    (r N : ℕ) (w : Labels J N) (z : X × (Fin s → D))
    (v : EuclideanSpace ℝ (Coordinates G)) :
    inclusion (selected R t (fiber a) r N w z v) =
      selected R t (regular a) r N w z (inclusion v) := by
  induction N generalizing z with
  | zero => rfl
  | succ n ih =>
    change inclusion (fiber a _ (selected R t (fiber a) r n w.2 _ v)) = _
    rw [inclusion_fiber, ih]
    rfl

theorem average_inclusion (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G)
    (r N : ℕ) (v : EuclideanSpace ℝ (Coordinates G)) :
    inclusion (selectedAverage R t (fiber a) r N v) =
      selectedAverage R t (regular a) r N (inclusion v) := by
  simp only [selectedAverage, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_sum, inclusion_fiber, selected_inclusion]

/-- Converts the actual restricted finite operator norm to the spectral definition
on zero-mean functions of the TRUE Cayley word multiset. -/
theorem word_spectral_of_norm (R : OuterRotation X D) (t : J → Fin s → D) (a : X → G)
    (r N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hnorm : ‖selectedAverage R t (fiber a) r N‖ ≤ B) :
    GKDistance.SpectralBound (normalizedAdj (wordLabels R t a r N)) B := by
  refine ⟨hB, ?_⟩
  intro f hf
  let f0 : space (G := G) := ⟨WithLp.toLp 2 f, hf⟩
  let v := coordinates f0
  have hi : inclusion v = WithLp.toLp 2 f := by
    change (coordinates.symm (coordinates f0)).val = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have he : (WithLp.toLp 2 (normalizedAdj (wordLabels R t a r N) f) : EuclideanSpace ℝ G) =
      inclusion (selectedAverage R t (fiber a) r N v) := by
    rw [average_inclusion, hi]
    ext g
    exact normalizedAdj_selected R t a r N (WithLp.toLp 2 f) g
  have hn : ‖(WithLp.toLp 2 (normalizedAdj (wordLabels R t a r N) f) : EuclideanSpace ℝ G)‖ ≤
      B * ‖(WithLp.toLp 2 f : EuclideanSpace ℝ G)‖ := by
    rw [he, inclusion_norm]
    calc
      _ ≤ ‖selectedAverage R t (fiber a) r N‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = _ := by rw [← inclusion_norm v, hi]
  have hs := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)) |>.mpr hn
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow,
    GKDistance.energy] using hs

variable [Nonempty (Coordinates G)]
/-- Repeated frozen block bounds now apply to the true nontrivial Cayley word
adjacency; the remaining hypotheses are concrete base/auxiliary spectral data. -/
theorem actual_word_spectral (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (a : X → G) (lX b : ℝ) (hlX : 0 ≤ lX) (hb : 0 ≤ b)
    (herror : ‖baseAdjacency (K := Coordinates G) R - baseProjection‖ ≤ lX)
    (hbias : ‖((baseProjection (X := X) (K := Coordinates G)).comp
      (baseFiber (fiber a) (fiber_norm a))).comp baseProjection‖ ≤ b)
    (hparam : b+2*lX ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    GKDistance.SpectralBound (normalizedAdj (wordLabels R t a 0 N))
      ((l^s+(s : ℝ)*l^(s-1)+(s : ℝ)^2*l^(s-3))^(N/s)) := by
  have hl0 := h.1
  exact word_spectral_of_norm R t a 0 N _ (by positivity)
    (selected_repeated_blocks R t l h hl (fiber a) (fiber_norm a)
      lX b hlX hb herror hbias hparam hs N)
end
end FractionalDimension.WideMeanZero
