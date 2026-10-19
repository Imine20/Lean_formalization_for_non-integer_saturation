import FractionalDimension.CayleyNormalization
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxHeartbeats 2000000
namespace FractionalDimension.ParameterPadding
open scoped BigOperators
open GKDistance CongruenceExpanders
noncomputable section

/-- Additional indices are identity occurrences, including multiplicities. -/
def labels {I G : Type*} [Group G] (a : I → G) (k : ℕ) : I ⊕ Fin k → G :=
  Sum.elim a (fun _ => 1)

variable {I G : Type*} [Fintype I] [Nonempty I] [Group G] [Fintype G]

theorem adjacency (a : I → G) (k : ℕ) (f : G → ℝ) (g : G) :
    normalizedAdj (labels a k) f g =
      ((Fintype.card I:ℝ)/(Fintype.card I+k)) * normalizedAdj a f g +
      ((k:ℝ)/(Fintype.card I+k))*f g := by
  classical
  simp only [normalizedAdj, leftAdj, labels, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Exact normalized gap loss of bounded identity padding. -/
theorem spectral (a : I → G) (nu : ℝ)
    (ha : SpectralBound (normalizedAdj a) nu) (k : ℕ) :
    SpectralBound (normalizedAdj (labels a k))
      (((Fintype.card I:ℝ)/(Fintype.card I+k))*nu +
        (k:ℝ)/(Fintype.card I+k)) := by
  have hh := spectral_add
    (spectral_scale ha ((Fintype.card I:ℝ)/(Fintype.card I+k)) (by positivity))
    (spectral_scale (spectral_id (G := G)) ((k:ℝ)/(Fintype.card I+k)) (by positivity))
  simpa only [mul_one, ← adjacency a k] using hh

theorem gap_lt_one (nu : ℝ) (hnu : nu < 1) (k : ℕ) :
    ((Fintype.card I:ℝ)/(Fintype.card I+k))*nu +
      (k:ℝ)/(Fintype.card I+k) < 1 := by
  have hd : (0:ℝ) < Fintype.card I := by positivity
  have hden : (0:ℝ) < Fintype.card I+k := by positivity
  rw [div_mul_eq_mul_div, ← add_div]
  apply (div_lt_one hden).mpr
  nlinarith

/-- A dyadic padded occurrence alphabet exists before any group is chosen. -/
theorem exists_dyadic_padding : ∃ h k : ℕ, Fintype.card I+k = 2^h := by
  let h := Fintype.card I
  have hh : Fintype.card I ≤ 2^h := (Nat.lt_two_pow_self).le
  exact ⟨h, 2^h-Fintype.card I, Nat.add_sub_of_le hh⟩

/-- Original inverse occurrences survive; each added identity is fixed. -/
def inverseLabels (a : I → G) (ha : InverseLabels a) (k : ℕ) :
    InverseLabels (labels a k) where
  pairing := Equiv.sumCongr ha.pairing (Equiv.refl _)
  involutive := by
    intro j
    cases j with
    | inl i => exact congrArg Sum.inl (ha.involutive i)
    | inr i => rfl
  inverse := by
    intro j
    cases j with
    | inl i => exact ha.inverse i
    | inr i => exact (inv_one).symm

@[simp] theorem card_labels (k : ℕ) : Fintype.card (I ⊕ Fin k) = Fintype.card I+k := by
  simp

@[simp] theorem labels_original (a : I → G) (k : ℕ) (i : I) :
    labels a k (Sum.inl i) = a i := rfl

@[simp] theorem labels_identity (a : I → G) (k : ℕ) (j : Fin k) :
    labels a k (Sum.inr j) = 1 := rfl

/-- The stated d/M loss, with M exactly the padded degree. -/
theorem loss_formula (nu : ℝ) (k : ℕ) :
    ((Fintype.card I:ℝ)/(Fintype.card I+k))*nu +
        (k:ℝ)/(Fintype.card I+k) =
      ((Fintype.card I:ℝ)/(Fintype.card I+k))*nu +
        (1-(Fintype.card I:ℝ)/(Fintype.card I+k)) := by
  have hd : (Fintype.card I:ℝ)+k ≠ 0 := by positivity
  field_simp
  <;> ring

end
end FractionalDimension.ParameterPadding
