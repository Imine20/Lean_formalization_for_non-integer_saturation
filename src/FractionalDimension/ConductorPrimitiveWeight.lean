import FractionalDimension.ConductorProjectors
import FractionalDimension.CentralizerCount

namespace FractionalDimension.ConductorCharacters
open Finset AddChar

theorem divisible_three_of_reduction_zero (u : ℕ) (a : ZMod (3^(u+1)))
    (ha : ConicRoots.modThree u a = 0) : ∃ b : ZMod (3^(u+1)), a = 3*b := by
  rw [← ZMod.natCast_zmod_val a, map_natCast] at ha
  have hd : 3 ∣ a.val := (ZMod.natCast_eq_zero_iff _ _).mp ha
  obtain ⟨t,ht⟩ := hd
  refine ⟨t, ?_⟩
  rw [← ZMod.natCast_zmod_val a, ht]
  push_cast
  rfl

theorem nonprimitive_divisible (u : ℕ) (A : C (u+1))
    (hA : ¬ CentralizerCount.Primitive u A.1 A.2.1 A.2.2) :
    ∃ B : C (u+1), A = (3 : ℕ) • B := by
  simp only [CentralizerCount.Primitive, not_or, not_not] at hA
  obtain ⟨a,ha⟩ := divisible_three_of_reduction_zero u A.1 hA.1
  obtain ⟨b,hb⟩ := divisible_three_of_reduction_zero u A.2.1 hA.2.1
  obtain ⟨c,hc⟩ := divisible_three_of_reduction_zero u A.2.2 hA.2.2
  refine ⟨(a,b,c), ?_⟩
  ext <;> simp [ha,hb,hc, nsmul_eq_mul]

theorem character_nsmul_swap (k : ℕ) (A X : C k) (m : ℕ) :
    character k (m • A) X = character k A (m • X) := by
  change ZMod.stdAddChar (2 * (m • A.1) * X.1 + (m • A.2.1) * X.2.2 +
    (m • A.2.2) * X.2.1) = ZMod.stdAddChar
      (2 * A.1 * (m • X.1) + A.2.1 * (m • X.2.2) + A.2.2 * (m • X.2.1))
  simp only [nsmul_eq_mul]
  congr 1
  ring

theorem nonprimitive_trivial_on_three_torsion (u : ℕ) (A Y : C (u+1))
    (hA : ¬ CentralizerCount.Primitive u A.1 A.2.1 A.2.2) (hY : (3 : ℕ) • Y = 0) :
    character (u+1) A Y = 1 := by
  obtain ⟨B,rfl⟩ := nonprimitive_divisible u A hA
  rw [character_nsmul_swap, hY, map_zero_eq_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Primitive Fourier mass follows from an actual nontrivial three-torsion action. -/
theorem exists_primitive_weight (u : ℕ)
    (ρ : Representation ℂ (Multiplicative (C (u+1))) V)
    (Y : C (u+1)) (hY : (3 : ℕ) • Y = 0)
    (hρ : ρ (Multiplicative.ofAdd Y) ≠ 1) :
    ∃ A : C (u+1), CentralizerCount.Primitive u A.1 A.2.1 A.2.2 ∧
      ∃ v : V, projector (u+1) ρ A v ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hρ
  ext v
  have hs : ∑ A : C (u+1), projector (u+1) ρ A v = v := by
    simpa only [← LinearMap.sum_apply, sum_projector, Module.End.one_apply]
  rw [← hs, map_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hp : CentralizerCount.Primitive u A.1 A.2.1 A.2.2
  · simp [h A hp v]
  · rw [action_projector, nonprimitive_trivial_on_three_torsion u A Y hp hY, one_smul]

end FractionalDimension.ConductorCharacters
