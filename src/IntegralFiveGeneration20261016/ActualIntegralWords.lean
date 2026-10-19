import ConductorTower20261016.FixedGenerators
import ConductorTower20261016.FiniteEnergy

/-!
# Actual integral five-occurrence generation and finite-transporter bounds

The ambient group is the original SL(2,Z).  Occurrence indices are retained even
when reduction makes their matrix values repeat or become the identity.  A fixed
finite integral transporter family has one word bound chosen before all quotient
levels; no logarithmic relation between entry height and word length is asserted.
The energy comparison reuses the previously proved genuine finite-word inequality.
-/

namespace IntegralFiveGeneration20261016
open Matrix
open scoped MatrixGroups BigOperators
open ConductorTower20261016
open FractionalDimension.ConductorRestriction

/-- Mathlib's actual integral S,T generation applies to the original five list. -/
theorem ambient_five_generates :
    Subgroup.closure {g : SL(2, ℤ) | g ∈ ambientList} = ⊤ := by
  apply top_unique
  rw [← SpecialLinearGroup.SL2Z_generators]
  apply Subgroup.closure_mono
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> simp [ambientList]

/-- The index is an occurrence of the ordered list, not a deduplicated generator. -/
def integralLetter (i : Fin 5) : SL(2, ℤ) := ambientList.get i

def integralWord (w : List (Fin 5)) : SL(2, ℤ) := (w.map integralLetter).prod

def quotientMap (n : ℕ) : SL(2, ℤ) →* G n :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n)))

def reducedLetter (n : ℕ) (i : Fin 5) : G n := quotientMap n (integralLetter i)

def reducedWord (n : ℕ) (w : List (Fin 5)) : G n :=
  (w.map (reducedLetter n)).prod

theorem integralLetter_mem (i : Fin 5) : integralLetter i ∈ ambientList := by
  fin_cases i <;> simp [integralLetter, ambientList]

theorem exists_integral_occurrence (a : SL(2, ℤ)) (ha : a ∈ ambientList) :
    ∃ i : Fin 5, integralLetter i = a := by
  simp only [ambientList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

/-- Lift any value-word to actual occurrences without changing its length/order. -/
theorem lift_value_word (v : List (SL(2, ℤ)))
    (hv : ∀ a ∈ v, a ∈ ambientList) :
    ∃ w : List (Fin 5), w.map integralLetter = v := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons a v ih =>
    obtain ⟨i, hi⟩ := exists_integral_occurrence a (hv a (by simp))
    obtain ⟨w, hw⟩ := ih (fun b hb => hv b (by simp [hb]))
    exact ⟨i :: w, by simp only [List.map_cons, hi, hw]⟩

/-- Every actual integral determinant-one matrix is a word in these occurrences. -/
theorem integral_word_exists (g : SL(2, ℤ)) :
    ∃ w : List (Fin 5), integralWord w = g := by
  obtain ⟨v, hv, hp⟩ := generating_words ambientList ambientList_inv ambient_five_generates g
  obtain ⟨w, hw⟩ := lift_value_word v hv
  exact ⟨w, by simpa only [integralWord, hw] using hp⟩

theorem reducedLetter_mem (n : ℕ) (i : Fin 5) : reducedLetter n i ∈ reducedList n := by
  apply List.mem_map.mpr
  exact ⟨integralLetter i, integralLetter_mem i, rfl⟩

/-- Reduction is literally applied to the same integral ordered word. -/
theorem reducedWord_eq_map (n : ℕ) (w : List (Fin 5)) :
    reducedWord n w = quotientMap n (integralWord w) := by
  induction w with
  | nil => simp [reducedWord, integralWord]
  | cons a w ih =>
    simpa only [reducedWord, integralWord, List.map_cons, List.prod_cons, map_mul,
      reducedLetter] using congrArg (fun b => reducedLetter n a * b) ih

/-- One bound and one integral word per transporter work simultaneously at all levels.
The bound depends on F; F may be empty and may contain the identity. -/
theorem finite_transporter_word_bound (F : Finset (SL(2, ℤ))) :
    ∃ K : ℕ, ∀ g ∈ F, ∃ w : List (Fin 5),
      w.length ≤ K ∧ integralWord w = g ∧
        ∀ n : ℕ, reducedWord n w = quotientMap n g := by
  classical
  choose w hw using integral_word_exists
  refine ⟨∑ g ∈ F, (w g).length, ?_⟩
  intro g hg
  refine ⟨w g, Finset.single_le_sum (f := fun g => (w g).length) (fun _ _ => Nat.zero_le _) hg, hw g, ?_⟩
  intro n
  rw [reducedWord_eq_map, hw g]

/-- Five occurrences remain present even at level zero, where all values coincide. -/
theorem exact_five_occurrences (n : ℕ) :
    (reducedList n).length = 5 ∧
      reducedList n = ambientList.map (quotientMap n) := ⟨rfl, rfl⟩

/-- A true word-energy comparison, preserving the original list multiplicities. -/
theorem occurrence_word_displacement (n : ℕ) (w : List (Fin 5)) (f : G n → ℝ) :
    displacement (reducedWord n w) f ≤
      (4 : ℝ)^w.length * rawEnergy (reducedList n) f := by
  have hm : ∀ a ∈ w.map (reducedLetter n), a ∈ reducedList n := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact reducedLetter_mem n i
  simpa only [reducedWord, List.length_map] using
    word_displacement (reducedList n) (w.map (reducedLetter n)) hm f

/-- For fixed F the same finite comparison constant works for every level and function.
This does not assert a uniform Poincare gap or a height-dependent word estimate. -/
theorem finite_transporter_raw_energy (F : Finset (SL(2, ℤ))) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ f : G n → ℝ,
      (∑ g ∈ F, displacement (quotientMap n g) f) ≤
        (F.card : ℝ) * (4 : ℝ)^K * rawEnergy (reducedList n) f := by
  classical
  obtain ⟨K, hK⟩ := finite_transporter_word_bound F
  refine ⟨K, ?_⟩
  intro n f
  calc
    (∑ g ∈ F, displacement (quotientMap n g) f) ≤
        ∑ _g ∈ F, (4 : ℝ)^K * rawEnergy (reducedList n) f := by
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨w, hw, _, hr⟩ := hK g hg
      rw [← hr n]
      exact (occurrence_word_displacement n w f).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw)
          (rawEnergy_nonneg (reducedList n) f))
    _ = _ := by simp; ring

/-- The normalized finite-transporter energy is controlled uniformly over levels.
The constant is positive even when F is empty; its dependence on F is retained. -/
theorem finite_transporter_energy_comparison (F : Finset (SL(2, ℤ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ f : G n → ℝ,
      (∑ g ∈ F, displacement (quotientMap n g) f) / (2 * (Fintype.card (G n) : ℝ)) ≤
        C * energy (reducedList n) f := by
  classical
  obtain ⟨K, hK⟩ := finite_transporter_raw_energy F
  refine ⟨5 * ((F.card : ℝ) + 1) * (4 : ℝ)^K, by positivity, ?_⟩
  intro n f
  have hN : (0 : ℝ) < Fintype.card (G n) := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) ≤ (4 : ℝ)^K := pow_nonneg (by norm_num) _
  have hc : (F.card : ℝ) * (4 : ℝ)^K ≤ ((F.card : ℝ) + 1) * (4 : ℝ)^K := by
    nlinarith
  calc
    (∑ g ∈ F, displacement (quotientMap n g) f) / (2 * (Fintype.card (G n) : ℝ)) ≤
        ((F.card : ℝ) * (4 : ℝ)^K * rawEnergy (reducedList n) f) /
          (2 * (Fintype.card (G n) : ℝ)) :=
      div_le_div_of_nonneg_right (hK n f) (by positivity)
    _ ≤ (((F.card : ℝ) + 1) * (4 : ℝ)^K * rawEnergy (reducedList n) f) /
          (2 * (Fintype.card (G n) : ℝ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (rawEnergy_nonneg (reducedList n) f)) (by positivity)
    _ = 5 * ((F.card : ℝ) + 1) * (4 : ℝ)^K * energy (reducedList n) f := by
      simp only [energy, reducedList_length]
      field_simp
      ring

end IntegralFiveGeneration20261016