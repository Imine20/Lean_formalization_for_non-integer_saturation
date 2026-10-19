import FractionalDimension.ConductorCharacters
import Mathlib.LinearAlgebra.Dimension.Finite

namespace FractionalDimension.ConductorCharacters
open Finset AddChar
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The actual Fourier average, for any action of the coefficient group. -/
noncomputable def projector (k : ℕ) (ρ : Representation ℂ (Multiplicative (C k)) V)
    (A : C k) : Module.End ℂ V :=
  (3^(3*k) : ℂ)⁻¹ • ∑ X : C k, character k A (-X) • ρ (Multiplicative.ofAdd X)

theorem projector_apply (k : ℕ) (ρ : Representation ℂ (Multiplicative (C k)) V)
    (A : C k) (v : V) :
    projector k ρ A v = (3^(3*k) : ℂ)⁻¹ •
      ∑ X : C k, character k A (-X) • ρ (Multiplicative.ofAdd X) v := by
  simp [projector, LinearMap.sum_apply]

theorem sum_projector (k : ℕ) (ρ : Representation ℂ (Multiplicative (C k)) V) :
    ∑ A : C k, projector k ρ A = 1 := by
  classical
  unfold projector
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_dual]
  simp only [neg_eq_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, show Multiplicative.ofAdd (0 : C k) = 1 from rfl, map_one]
  norm_num

/-- The projector image is a weight space; this is proved by translation of the finite sum. -/
theorem action_projector (k : ℕ) (ρ : Representation ℂ (Multiplicative (C k)) V)
    (A Y : C k) (v : V) :
    ρ (Multiplicative.ofAdd Y) (projector k ρ A v) =
      character k A Y • projector k ρ A v := by
  classical
  rw [projector_apply, map_smul, map_sum]
  rw [smul_comm (character k A Y)]
  congr 1
  rw [smul_sum]
  simp only [map_smul, ← Module.End.mul_apply, ← map_mul]
  apply Fintype.sum_equiv (Equiv.addLeft Y)
  intro X
  change character k A (-X) • ρ (Multiplicative.ofAdd (Y+X)) v =
    character k A Y • (character k A (-(Y+X)) • ρ (Multiplicative.ofAdd (Y+X)) v)
  rw [smul_smul, ← map_add_eq_mul]
  congr 2
  abel

/-- Orthogonality evaluated on a weight vector, with no decomposition hypothesis. -/
theorem projector_weight (k : ℕ) (ρ : Representation ℂ (Multiplicative (C k)) V)
    (A B : C k) (v : V)
    (hv : ∀ X : C k, ρ (Multiplicative.ofAdd X) v = character k A X • v) :
    projector k ρ B v = if A = B then v else 0 := by
  classical
  rw [projector_apply]
  simp_rw [hv, smul_smul]
  have hh (X : C k) : character k B (-X) * character k A X = character k (A-B) X := by
    simp only [character_apply, ← map_add_eq_mul, pairing, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_sub, Prod.snd_sub]
    congr 1
    ring
  simp_rw [hh]
  rw [← Finset.sum_smul, sum_character]
  by_cases h : A = B
  · subst A; simp
  · simp [sub_ne_zero.mpr h, h]

theorem weights_linearIndependent {ι : Type*} [Fintype ι] (k : ℕ)
    (ρ : Representation ℂ (Multiplicative (C k)) V) (A : ι → C k)
    (hA : Function.Injective A) (w : ι → V) (hw : ∀ i, w i ≠ 0)
    (hweight : ∀ i X, ρ (Multiplicative.ofAdd X) (w i) = character k (A i) X • w i) :
    LinearIndependent ℂ w := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hh := congrArg (projector k ρ (A i)) hf
  simp only [map_sum, map_smul, map_zero] at hh
  have hp (j : ι) : projector k ρ (A i) (w j) = if j = i then w j else 0 := by
    rw [projector_weight k ρ (A j) (A i) (w j) (hweight j)]
    simp only [hA.eq_iff]
  simp only [hp, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
  exact (smul_eq_zero.mp hh).resolve_right (hw i)

theorem weights_card_le_finrank {ι : Type*} [Fintype ι] [Module.Finite ℂ V] (k : ℕ)
    (ρ : Representation ℂ (Multiplicative (C k)) V) (A : ι → C k)
    (hA : Function.Injective A) (w : ι → V) (hw : ∀ i, w i ≠ 0)
    (hweight : ∀ i X, ρ (Multiplicative.ofAdd X) (w i) = character k (A i) X • w i) :
    Fintype.card ι ≤ Module.finrank ℂ V :=
  (weights_linearIndependent k ρ A hA w hw hweight).fintype_card_le_finrank

end FractionalDimension.ConductorCharacters
