import FractionalDimension.WideGenuineGapAmplification

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open CongruenceExpanders
noncomputable section
variable {G I U : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
  [Fintype U] [Nonempty U]

theorem normalized_product_spectral (a : I → G) (b : U → G) (l r : ℝ)
    (ha : GKDistance.SpectralBound (normalizedAdj a) l)
    (hb : GKDistance.SpectralBound (normalizedAdj b) r) :
    GKDistance.SpectralBound (normalizedAdj (productLabels a b)) (l*r) := by
  apply (normalized_iff _ _).mpr
  have hh := product_spectral a b ((normalized_iff a l).mp ha) ((normalized_iff b r).mp hb)
  simpa only [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hh

/-- All q-letter occurrence words, in the exact order used by productLabels. -/
def powerWords (I : Type*) : (q : ℕ) → Labels I q → List I :=
  Nat.rec (motive := fun q => Labels I q → List I) (fun _ => [])
    (fun _ prev p => prev p.2 ++ [p.1])

@[simp] theorem powerWords_length (q : ℕ) (w : Labels I q) :
    (powerWords I q w).length = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (powerWords I q w.2 ++ [w.1]).length = q+1
    rw [List.length_append, ih]
    rfl

def powerLabels (a : I → G) (q : ℕ) : Labels I q → G :=
  fun w => wordEval a (powerWords I q w)

theorem powerLabels_succ (a : I → G) (q : ℕ) :
    powerLabels a (q+1) = productLabels a (powerLabels a q) := by
  funext p
  change wordEval a (powerWords I q p.2 ++ [p.1]) = _
  rw [wordEval_append]
  simp only [wordEval_cons, wordEval_nil, mul_one]
  rfl

/-- Genuine prepower gap, with exact occurrence cardinal d^q and no deduplication. -/
theorem powerLabels_spectral (a : I → G) (nu : ℝ)
    (h : GKDistance.SpectralBound (normalizedAdj a) nu) (q : ℕ) :
    GKDistance.SpectralBound (normalizedAdj (powerLabels a q)) (nu^q) := by
  induction q with
  | zero =>
    have he : normalizedAdj (powerLabels a 0) = (fun f : G → ℝ => f) := by
      funext f g
      simp [normalizedAdj, GKDistance.leftAdj, Labels, powerLabels, powerWords,
        wordEval, Fintype.card_ulift]
    rw [he, pow_zero]
    exact spectral_id
  | succ q ih =>
    rw [powerLabels_succ]
    have hh := normalized_product_spectral a (powerLabels a q) nu (nu^q) h ih
    simpa only [pow_succ, mul_comm] using hh

theorem normalized_reindex (e : U ≃ I) (a : I → G) :
    normalizedAdj (fun u => a (e u)) = normalizedAdj a := by
  funext f g
  simp only [normalizedAdj, leftAdj_reindex e a, Fintype.card_congr e]
end
end FractionalDimension.WideWordOccurrences
