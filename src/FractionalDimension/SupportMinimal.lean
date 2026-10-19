import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic

/-! Support-minimal nonzero words span every finite binary linear code.
The proof uses strong induction on support cardinality, as in reference.tex. -/
namespace FractionalDimension
namespace SupportMinimal

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The coordinate support, with precisely the specified finite-set convention. -/
def support {n : ℕ} (w : Word n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i != 0)

@[simp] theorem mem_support {n : ℕ} (w : Word n) (i : Fin n) :
    i ∈ support w ↔ w i ≠ 0 := by simp [support]

/-- A nonzero codeword having no nonzero codeword of proper sub-support. -/
def IsMinimal {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (w : Word n) : Prop :=
  w ∈ C ∧ w ≠ 0 ∧ ∀ u ∈ C, u ≠ 0 → ¬ support u ⊂ support w

/-- Binary cancellation at a coordinate where both entries are nonzero. -/
theorem binary_add_eq_zero (a b : ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) :
    a + b = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

/-- Adding a nonzero sub-supported word strictly reduces support. -/
theorem support_add_ssubset {n : ℕ} (w u : Word n) (hu : u ≠ 0)
    (hsub : support u ⊆ support w) : support (w + u) ⊂ support w := by
  classical
  have hle : support (w + u) ⊆ support w := by
    intro i hi
    simp only [mem_support, Pi.add_apply] at hi ⊢
    by_contra hw
    have hui : u i = 0 := by
      by_contra hui
      exact (mem_support w i).mp (hsub ((mem_support u i).mpr hui)) hw
    exact hi (by simp [hw, hui])
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hle, ?_⟩
  intro heq
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    ext i
    simpa using not_exists.mp h i
  have hwi := (mem_support w i).mp (hsub ((mem_support u i).mpr hi))
  have hin : i ∈ support (w + u) := heq.symm ▸ hsub ((mem_support u i).mpr hi)
  exact (mem_support (w + u) i).mp hin (binary_add_eq_zero _ _ hwi hi)

/-- Every codeword lies in the span of support-minimal nonzero codewords. -/
theorem mem_span_minimal {n : ℕ} (C : Submodule (ZMod 2) (Word n))
    (w : Word n) (hw : w ∈ C) :
    w ∈ Submodule.span (ZMod 2) {v | IsMinimal C v} := by
  classical
  generalize hk : (support w).card = k
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hz : w = 0
    · subst w; exact Submodule.zero_mem _
    by_cases hm : IsMinimal C w
    · exact Submodule.subset_span hm
    have hex : ∃ u, u ∈ C ∧ u ≠ 0 ∧ support u ⊂ support w := by
      have hm' : ¬ ∀ u ∈ C, u ≠ 0 → ¬ support u ⊂ support w :=
        fun h => hm ⟨hw, hz, h⟩
      push_neg at hm'
      exact hm'
    obtain ⟨u, huC, hu0, hus⟩ := hex
    have huSpan := ih (support u).card (hk ▸ Finset.card_lt_card hus) u huC rfl
    have hsum := support_add_ssubset w u hu0 hus.subset
    have hsumSpan := ih (support (w + u)).card (hk ▸ Finset.card_lt_card hsum)
      (w + u) (C.add_mem hw huC) rfl
    have hcancel : (w + u) + u = w := by
      ext i
      simp only [Pi.add_apply]
      have h : u i + u i = 0 := ZModModule.add_self (u i)
      rw [add_assoc, h, add_zero]
    rw [← hcancel]
    exact Submodule.add_mem _ hsumSpan huSpan

/-- The support-minimal nonzero words span the entire binary code. -/
theorem span_minimal_eq {n : ℕ} (C : Submodule (ZMod 2) (Word n)) :
    Submodule.span (ZMod 2) {v | IsMinimal C v} = C := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ h => h.1)
  · intro w hw
    exact mem_span_minimal C w hw

/-- The same generating statement inside the code as a vector space. -/
theorem span_minimal_subtype_eq_top {n : ℕ}
    (C : Submodule (ZMod 2) (Word n)) :
    Submodule.span (ZMod 2) {v : C | IsMinimal C (v : Word n)} = ⊤ := by
  apply Submodule.map_injective_of_injective C.injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top]
  have himage : C.subtype '' {v : C | IsMinimal C (v : Word n)} =
      {v | IsMinimal C v} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hw
      exact ⟨⟨w, hw.1⟩, hw, rfl⟩
  rw [himage, span_minimal_eq]

/-- A finite basis can be chosen entirely from support-minimal nonzero words.
Its vectors are linearly independent and span `C` by the `Basis` interface. -/
theorem exists_minimal_basis {n : ℕ} (C : Submodule (ZMod 2) (Word n)) :
    ∃ s : Set C, s.Finite ∧ ∃ b : Module.Basis s (ZMod 2) C,
      ∀ i, IsMinimal C (b i : Word n) := by
  classical
  let hs : ⊤ ≤ Submodule.span (ZMod 2) {v : C | IsMinimal C (v : Word n)} :=
    le_of_eq (span_minimal_subtype_eq_top C).symm
  let b := Module.Basis.ofSpan hs
  refine ⟨_, Set.toFinite _, b, ?_⟩
  intro i
  exact Module.Basis.ofSpan_subset hs ⟨i, rfl⟩

end SupportMinimal
end FractionalDimension
