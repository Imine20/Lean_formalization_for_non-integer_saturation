import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace Schreier
variable {Q K I : Type*} [Group Q] [Group K]
variable (π : Q →* K) (t : K → Q) (ht : ∀ k, π (t k) = k)

def coordinates : π.ker × K ≃ Q where
  toFun p := p.1 * t p.2
  invFun q := (⟨q * (t (π q))⁻¹, by simp [MonoidHom.mem_ker, ht, mul_assoc]⟩, π q)
  left_inv p := by
    rcases p with ⟨h,k⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [map_mul, show π h = 1 from h.property, ht]
    · simp [show π h = 1 from h.property, ht]
  right_inv q := by simp

def label (a : I → Q) (p : K × I) : π.ker :=
  ⟨t p.1 * a p.2 * (t (p.1 * π (a p.2)))⁻¹, by
    simp [MonoidHom.mem_ker, ht, mul_assoc]⟩

theorem coordinate_step (a : I → Q) (h : π.ker) (k : K) (i : I) :
    coordinates π t ht (h * label π t ht a (k,i), k * π (a i)) =
      coordinates π t ht (h,k) * a i := by
  simp [coordinates, label, mul_assoc]

def reverse (a : I → Q) (inv : I → I) (p : K × I) : K × I :=
  (p.1 * π (a p.2), inv p.2)

theorem reverse_involutive (a : I → Q) (inv : I → I)
    (hi : Function.Involutive inv) (ha : ∀ i, a (inv i) = (a i)⁻¹) :
    Function.Involutive (reverse π a inv) := by
  intro p
  rcases p with ⟨k,i⟩
  simp [reverse, ha, hi i, mul_assoc]

theorem label_reverse (a : I → Q) (inv : I → I)
    (ha : ∀ i, a (inv i) = (a i)⁻¹) (p : K × I) :
    label π t ht a (reverse π a inv p) = (label π t ht a p)⁻¹ := by
  apply Subtype.ext
  simp [label, reverse, ha, mul_assoc]

variable [Fintype Q] [Fintype K] [Fintype I]
noncomputable instance kernelFintype : Fintype π.ker := Fintype.ofFinite _

def lift (f : π.ker → ℝ) (q : Q) : ℝ := f ((coordinates π t ht).symm q).1

theorem lift_coordinates (f : π.ker → ℝ) (h : π.ker) (k : K) :
    lift π t ht f (coordinates π t ht (h,k)) = f h := by
  simp [lift]

theorem sum_lift (f : π.ker → ℝ) :
    ∑ q, lift π t ht f q = (Fintype.card K : ℝ) * ∑ h, f h := by
  rw [← (coordinates π t ht).sum_comp]
  simp [lift, Fintype.sum_prod_type, Finset.mul_sum]

theorem card_coordinates (t : K → Q) (ht : ∀ k, π (t k) = k) : Fintype.card Q = Fintype.card π.ker * Fintype.card K := by
  simpa using (Fintype.card_congr (coordinates π t ht)).symm

def normSq {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, (f x)^2) / Fintype.card X

def energy {X J : Type*} [Group X] [Fintype X] [Fintype J]
    (a : J → X) (f : X → ℝ) : ℝ :=
  (∑ x, ∑ j, (f (x * a j) - f x)^2) /
    (2 * (Fintype.card X : ℝ) * Fintype.card J)

theorem norm_lift (f : π.ker → ℝ) :
    normSq (lift π t ht f) = normSq f := by
  have hs := sum_lift π t ht (fun h => (f h)^2)
  change (∑ q, (lift π t ht f q)^2) / _ = _
  have he : (∑ q, (lift π t ht f q)^2) =
      (Fintype.card K : ℝ) * ∑ h, (f h)^2 := hs
  rw [he, card_coordinates π t ht]
  have hk : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Nat.cast_mul, normSq]
  field_simp

 theorem energy_sum (a : I → Q) (f : π.ker → ℝ) :
    (∑ q, ∑ i, (lift π t ht f (q * a i) - lift π t ht f q)^2) =
      ∑ h, ∑ p : K × I, (f (h * label π t ht a p) - f h)^2 := by
  rw [← (coordinates π t ht).sum_comp]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [← coordinate_step π t ht a h k i, lift_coordinates, lift_coordinates]

theorem energy_lift (a : I → Q) (f : π.ker → ℝ) :
    energy a (lift π t ht f) = energy (label π t ht a) f := by
  unfold energy
  rw [energy_sum π t ht, card_coordinates π t ht, Fintype.card_prod]
  push_cast
  congr 1 <;> ring

def Poincare {X J : Type*} [Group X] [Fintype X] [Fintype J]
    (a : J → X) (gap : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → gap * normSq f ≤ energy a f

/-- Exact normalized transfer; repeated and identity occurrences are retained. -/
theorem transfer (a : I → Q) (gap : ℝ) (hgap : Poincare a gap) :
    Poincare (label π t ht a) gap := by
  intro f hf
  have hz : ∑ q, lift π t ht f q = 0 := by rw [sum_lift, hf, mul_zero]
  have h := hgap (lift π t ht f) hz
  rwa [norm_lift, energy_lift] at h
end Schreier

namespace Schreier
variable {Q K I : Type*} [Group Q] [Group K]
variable (π : Q →* K) (t : K → Q) (ht : ∀ k, π (t k) = k)

def inverseEquiv (a : I → Q) (inv : I → I)
    (hi : Function.Involutive inv) (ha : ∀ i, a (inv i) = (a i)⁻¹) :
    (K × I) ≃ (K × I) where
  toFun := reverse π a inv
  invFun := reverse π a inv
  left_inv := reverse_involutive π a inv hi ha
  right_inv := reverse_involutive π a inv hi ha

noncomputable def sectionOfSurjective (hs : Function.Surjective π) (k : K) : Q :=
  Classical.choose (hs k)

theorem sectionOfSurjective_spec (hs : Function.Surjective π) (k : K) :
    π (sectionOfSurjective π hs k) = k := Classical.choose_spec (hs k)

/-- Includes the degenerate empty occurrence case: energy uses real division by zero.
Applications asking for a positive degree should supply Nonempty I. -/
theorem occurrence_degree [Fintype K] [Fintype I] :
    Fintype.card (K × I) = Fintype.card K * Fintype.card I := Fintype.card_prod _ _

/-- The coordinate bijection also gives the exact lifted mean. -/
theorem mean_lift [Fintype Q] [Fintype K] (f : π.ker → ℝ) :
    (∑ q, lift π t ht f q) / Fintype.card Q =
      (∑ h, f h) / Fintype.card π.ker := by
  rw [sum_lift, card_coordinates π t ht]
  have hk : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
end Schreier

namespace Schreier
variable {Q K I : Type*} [Group Q] [Group K]

/-- A surjective quotient alone supplies a transversal; the inverse occurrence
pairing and the unchanged gap are conclusions for the very same label family. -/
theorem full_transfer [Fintype Q] [Fintype K] [Fintype I] [Nonempty I]
    (π : Q →* K) (hs : Function.Surjective π) (a : I → Q)
    (inv : I → I) (hi : Function.Involutive inv)
    (ha : ∀ i, a (inv i) = (a i)⁻¹) (gap : ℝ) (hg : Poincare a gap) :
    ∃ (s : K × I → π.ker) (r : (K × I) ≃ (K × I)),
      Function.Involutive r ∧ (∀ p, s (r p) = (s p)⁻¹) ∧
      Poincare s gap ∧
      Fintype.card (K × I) = Fintype.card K * Fintype.card I ∧
      0 < Fintype.card (K × I) := by
  let t := sectionOfSurjective π hs
  have ht : ∀ k, π (t k) = k := sectionOfSurjective_spec π hs
  exact ⟨label π t ht a, inverseEquiv π a inv hi ha,
    reverse_involutive π a inv hi ha, label_reverse π t ht a inv ha,
    transfer π t ht a gap hg, Fintype.card_prod _ _, Fintype.card_pos⟩
end Schreier
