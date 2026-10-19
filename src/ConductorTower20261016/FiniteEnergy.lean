import ConductorTower20261016.FiniteWords
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace ConductorTower20261016
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def displacement (g : G) (f : G → ℝ) : ℝ := ∑ x, (f (g*x) - f x)^2

def rawEnergy (s : List G) (f : G → ℝ) : ℝ := (s.map (fun a => displacement a f)).sum

def normSq (f : G → ℝ) : ℝ := (∑ x, (f x)^2) / Fintype.card G

def energy (s : List G) (f : G → ℝ) : ℝ :=
  rawEnergy s f / (2 * (Fintype.card G : ℝ) * s.length)

lemma displacement_nonneg (g : G) (f : G → ℝ) : 0 ≤ displacement g f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma rawEnergy_nonneg (s : List G) (f : G → ℝ) : 0 ≤ rawEnergy s f := by
  exact List.sum_nonneg (by simpa using fun a (ha : a ∈ s) => displacement_nonneg a f)

/-- Genuine translation of the finite group sum. -/
lemma sum_left_translate (a : G) (F : G → ℝ) : (∑ x, F (a*x)) = ∑ x, F x := by
  exact Equiv.sum_comp (Equiv.mulLeft a) F

lemma displacement_mul (a b : G) (f : G → ℝ) :
    displacement (a*b) f ≤ 2 * displacement a f + 2 * displacement b f := by
  have hp (x : G) : (f ((a*b)*x)-f x)^2 ≤
      2 * (f (a*(b*x))-f (b*x))^2 + 2 * (f (b*x)-f x)^2 := by
    rw [mul_assoc]
    nlinarith [sq_nonneg (f (a*(b*x)) - 2*f (b*x) + f x)]
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hp x)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_left_translate b (fun x => (f (a*x)-f x)^2), displacement] using hh

lemma displacement_le_raw (s : List G) (a : G) (ha : a ∈ s) (f : G → ℝ) :
    displacement a f ≤ rawEnergy s f := by
  apply List.single_le_sum _ _
  · exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact displacement_nonneg b f

/-- Telescoping along a word, with the two-term Cauchy inequality at each step.
The deliberately coarse exponential coefficient avoids optimizing the finite base. -/
lemma word_displacement (s w : List G) (hw : ∀ a ∈ w, a ∈ s) (f : G → ℝ) :
    displacement w.prod f ≤ (4:ℝ)^w.length * rawEnergy s f := by
  induction w with
  | nil => simpa [displacement] using rawEnergy_nonneg s f
  | cons a w ih =>
    have ha := displacement_le_raw s a (hw a (by simp)) f
    have ht := ih (fun b hb => hw b (by simp [hb]))
    have hp := displacement_mul a w.prod f
    have he := rawEnergy_nonneg s f
    have hc : (1:ℝ) ≤ 4^w.length := one_le_pow₀ (by norm_num)
    simp only [List.prod_cons, List.length_cons, pow_succ]
    nlinarith

/-- A concrete bound obtained from the finite family of generating words. -/
theorem finite_displacement_bound (s : List G)
    (hinv : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : Subgroup.closure {g | g ∈ s} = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : G → ℝ,
      (∑ g, displacement g f) ≤ K * rawEnergy s f := by
  classical
  obtain ⟨L, hL⟩ := bounded_generating_words s hinv hgen
  refine ⟨(Fintype.card G : ℝ) * 4^L, mul_pos (by exact_mod_cast Fintype.card_pos) (by positivity), ?_⟩
  intro f
  calc
    ∑ g, displacement g f ≤ ∑ _g : G, (4:ℝ)^L * rawEnergy s f := by
      apply Finset.sum_le_sum
      intro g _
      obtain ⟨w, hw, hp, hl⟩ := hL g
      rw [← hp]
      exact (word_displacement s w hw f).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (rawEnergy_nonneg s f))
    _ = _ := by simp; ring
lemma sum_right_translate (a : G) (F : G → ℝ) : (∑ x, F (x*a)) = ∑ x, F x := by
  exact Equiv.sum_comp (Equiv.mulRight a) F

/-- Exact mean-zero pair identity, proved by translation reindexing. -/
lemma total_displacement (f : G → ℝ) (hf : ∑ x, f x = 0) :
    (∑ g, displacement g f) = 2 * (Fintype.card G : ℝ) * ∑ x, (f x)^2 := by
  unfold displacement
  rw [Finset.sum_comm]
  have hi (x : G) : (∑ g, (f (g*x)-f x)^2) =
      (∑ y, (f y)^2) + (Fintype.card G : ℝ) * (f x)^2 := by
    simp_rw [show ∀ g : G, (f (g*x)-f x)^2 =
      (f (g*x))^2 + (f x)^2 - (2*f x)*f (g*x) by intro g; ring]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_right_translate, hf, mul_zero, sub_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [sum_right_translate x (fun y => (f y)^2)]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Genuine normalized finite Cayley Poincare control for every mean-zero real
function. The list is an occurrence list, including repetitions and identities.
The gap is allowed to depend on this fixed finite group and this fixed list. -/
theorem finite_poincare (s : List G)
    (hinv : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : Subgroup.closure {g | g ∈ s} = ⊤) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ f : G → ℝ, (∑ x, f x) = 0 →
      gap * normSq f ≤ energy s f := by
  obtain ⟨K, hK, hbound⟩ := finite_displacement_bound s hinv hgen
  have hN : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN1 : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs (f : G → ℝ) (hf : ∑ x, f x = 0) :
      (∑ x, (f x)^2) ≤ K * rawEnergy s f := by
    have hb := hbound f
    rw [total_displacement f hf] at hb
    have hn : (0:ℝ) ≤ ∑ x, (f x)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  by_cases hz : s.length = 0
  · have he : s = [] := List.length_eq_zero_iff.mp hz
    subst s
    refine ⟨1, by norm_num, ?_⟩
    intro f hf
    have hb := hs f hf
    simp only [rawEnergy, List.map_nil, List.sum_nil, mul_zero] at hb
    simpa [normSq, energy, rawEnergy] using div_nonpos_of_nonpos_of_nonneg hb hN.le
  · have hlen : (0:ℝ) < s.length := by exact_mod_cast Nat.pos_of_ne_zero hz
    refine ⟨1 / (2*K*s.length), by positivity, ?_⟩
    intro f hf
    have hb : (∑ x, (f x)^2) / K ≤ rawEnergy s f := (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hs f hf)
    calc
      (1 / (2*K*s.length)) * normSq f =
          ((∑ x, (f x)^2) / K) / (2*(Fintype.card G : ℝ)*s.length) := by
        unfold normSq
        field_simp
        <;> ring
      _ ≤ energy s f := div_le_div_of_nonneg_right hb (by positivity)
end
end ConductorTower20261016
