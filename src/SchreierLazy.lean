import Schreier
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
noncomputable section
open scoped BigOperators
namespace SchreierLazy
variable {X S : Type*} [Group X] [Fintype X] [Fintype S] [Nonempty S]
def adjacency (a : S → X) (f : X → ℝ) (x : X) : ℝ :=
  (∑ s, f (x * a s)) / Fintype.card S
def inner (f h : X → ℝ) : ℝ := (∑ x, f x * h x) / Fintype.card X
def lazyLabels (a : S → X) : Sum S S → X := Sum.elim a (fun _ => 1)
def lazy (a : S → X) (f : X → ℝ) (x : X) : ℝ := (f x + adjacency a f x) / 2
 theorem card_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
 theorem translate_sum (b : X) (f : X → ℝ) : ∑ x, f (x*b) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun _ => rfl)
 theorem mean_preserved (a : S → X) (f : X → ℝ) :
    ∑ x, adjacency a f x = ∑ x, f x := by
  unfold adjacency
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [translate_sum]
  simp [ne_of_gt (card_pos (S := S))]
 omit [Fintype X] in
 theorem lazy_adjacency (a : S → X) (f : X → ℝ) :
    adjacency (lazyLabels a) f = lazy a f := by
  funext x
  simp [adjacency, lazyLabels, Fintype.sum_sum_type, Fintype.card_sum, lazy]
  field_simp
  ring
 theorem lazy_mean (a : S → X) (f : X → ℝ) : ∑ x, lazy a f x = ∑ x, f x := by
  simp only [lazy, ← Finset.sum_div, Finset.sum_add_distrib, mean_preserved]
  ring
 theorem averaging_contraction (a : S → X) (f : X → ℝ) :
    Schreier.normSq (adjacency a f) ≤ Schreier.normSq f := by
  have hd := card_pos (S := S)
  have point (x : X) : (adjacency a f x)^2 ≤ (∑ s, (f (x*a s))^2) / Fintype.card S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : S => (1 : ℝ)) (fun s => f (x*a s))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    dsimp [adjacency]
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hd) hd]
    nlinarith
  unfold Schreier.normSq
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ x, (∑ s, (f (x*a s))^2) / Fintype.card S := Finset.sum_le_sum fun x _ => point x
    _ = ∑ x, (f x)^2 := by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [translate_sum (f := fun x => (f x)^2)]
      simp [ne_of_gt hd]
 theorem energy_identity (a : S → X) (f : X → ℝ) :
    Schreier.energy a f = Schreier.normSq f - inner f (adjacency a f) := by
  have hd : (Fintype.card S : ℝ) ≠ 0 := ne_of_gt (card_pos (S := S))
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (∑ x, ∑ s, (f (x*a s))^2) = (Fintype.card S : ℝ) * ∑ x, (f x)^2 := by
    rw [Finset.sum_comm]
    simp_rw [translate_sum (f := fun x => (f x)^2)]
    simp
  have hc : (∑ x, f x * (∑ s, f (x*a s))) = ∑ x, ∑ s, f x * f (x*a s) := by
    simp_rw [Finset.mul_sum]
  unfold Schreier.energy Schreier.normSq inner adjacency
  simp only [← mul_div_assoc, ← Finset.sum_div]
  field_simp
  have he : (∑ x, ∑ s, (f (x*a s) - f x)^2) =
      (∑ x, ∑ s, (f (x*a s))^2) +
      (Fintype.card S : ℝ) * (∑ x, (f x)^2) - 2 * (∑ x, ∑ s, f x * f (x*a s)) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [mul_comm, mul_assoc]
    ring
  rw [he, hs, hc]
  ring
 omit [Nonempty S] in
 theorem lazy_norm (a : S → X) (f : X → ℝ) :
    Schreier.normSq (lazy a f) =
      (Schreier.normSq f + 2 * inner f (adjacency a f) + Schreier.normSq (adjacency a f))/4 := by
  have h : (∑ x, (lazy a f x)^2) =
      ((∑ x, (f x)^2) + 2 * (∑ x, f x * adjacency a f x) +
        (∑ x, (adjacency a f x)^2))/4 := by
    simp only [lazy, div_pow, add_sq, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum]
    norm_num
  unfold Schreier.normSq inner
  rw [h]
  ring
 theorem lazy_poincare (a : S → X) (g : ℝ)
    (hp : Schreier.Poincare a g) (f : X → ℝ) (hf : ∑ x, f x = 0) :
    Schreier.normSq (lazy a f) ≤ (1 - min g 1 / 2) * Schreier.normSq f := by
  have hn : 0 ≤ Schreier.normSq f := by unfold Schreier.normSq; positivity
  have hc := averaging_contraction a f
  have he := hp f hf
  rw [energy_identity] at he
  rw [lazy_norm]
  have hm := mul_le_mul_of_nonneg_right (min_le_left g 1) hn
  nlinarith
 theorem rate (g : ℝ) (hg : 0 < g) :
    0 < Real.sqrt (1 - min g 1 / 2) ∧ Real.sqrt (1 - min g 1 / 2) < 1 := by
  have hp : 0 < min g 1 := lt_min hg (by norm_num)
  have hb := min_le_right g (1 : ℝ)
  constructor
  · apply Real.sqrt_pos.2; linarith
  · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2; norm_num; linarith
end SchreierLazy
