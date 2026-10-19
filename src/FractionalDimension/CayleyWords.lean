import FractionalDimension.CayleyNormalization

namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance
section
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

/-- Reindex labels by an equivalence, never by generator-image deduplication. -/
theorem leftAdj_reindex (e : I ≃ J) (a : J → G) :
    leftAdj (fun i => a (e i)) = leftAdj a := by
  funext f g
  exact Equiv.sum_comp e (fun j => f (a j * g))

def InverseLabels.reindex {a : J → G} (h : InverseLabels a) (e : I ≃ J) :
    InverseLabels (fun i => a (e i)) where
  pairing := (e.trans h.pairing).trans e.symm
  involutive i := by simp [show ∀ j, h.pairing (h.pairing j) = j from h.involutive]
  inverse i := by simp [h.inverse]

/-- Words evaluate in the actual, possibly noncommutative group. -/
def wordEval (a : I → G) (w : List I) : G := (w.map a).prod

omit [Fintype G] [Fintype I] in
@[simp] theorem wordEval_nil (a : I → G) : wordEval a [] = 1 := rfl
omit [Fintype G] [Fintype I] in
@[simp] theorem wordEval_cons (a : I → G) (i : I) (w : List I) :
    wordEval a (i :: w) = a i * wordEval a w := rfl

omit [Fintype G] [Fintype I] in
theorem wordEval_append (a : I → G) (v w : List I) :
    wordEval a (v ++ w) = wordEval a v * wordEval a w := by
  simp [wordEval, List.map_append, List.prod_append]

omit [Fintype G] [Fintype I] in
/-- Word inverse reverses occurrence order and inverts each label. -/
theorem wordEval_inverse (a : I → G) (h : InverseLabels a) (w : List I) :
    wordEval a (w.reverse.map h.pairing) = (wordEval a w)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      wordEval_append, wordEval_cons, wordEval_nil, mul_one, h.inverse, ih, mul_inv_rev]

omit [Fintype G] [Fintype I] in
/-- A finite selected collection of words carries the inverse pairing whenever
its word selection is closed under reverse-and-invert on occurrence labels. -/
def selectedWordInverse {W : Type*} (a : I → G) (h : InverseLabels a)
    (words : W → List I) (p : W ≃ W) (hp : Function.Involutive p)
    (hw : ∀ w, words (p w) = (words w).reverse.map h.pairing) :
    InverseLabels (fun w => wordEval a (words w)) where
  pairing := p
  involutive := hp
  inverse w := by rw [hw, wordEval_inverse a h]

/-- Translation is a genuine isometry for counting-measure energy. -/
theorem translation_energy (x : G) (f : G → ℝ) :
    energy (fun g => f (x * g)) = energy f :=
  Equiv.sum_comp (Equiv.mulLeft x) (fun g => (f g)^2)

/-- Constants and zero means interact with normalization exactly as expected. -/
theorem normalized_zero_mean (a : I → G) (f : G → ℝ) (hf : (∑ g, f g) = 0) :
    (∑ g, normalizedAdj a f g) = 0 := by
  simp only [normalizedAdj, ← Finset.mul_sum, leftAdj_sum, hf, mul_zero]

/-- Replication leaves normalized adjacency unchanged at every group element. -/
theorem normalized_replicate (a : I → G) [Nonempty J] :
    normalizedAdj (replicateLabels (J := J) a) = normalizedAdj a := by
  have hj : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext f g
  simp only [normalizedAdj, leftAdj_replicate, Fintype.card_prod, Nat.cast_mul]
  have he : (Fintype.card J : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ *
      (Fintype.card J : ℝ) = (Fintype.card I : ℝ)⁻¹ := by
    field_simp
  simp only [mul_inv_rev, ← mul_assoc, he]
end
end FractionalDimension.CongruenceExpanders
