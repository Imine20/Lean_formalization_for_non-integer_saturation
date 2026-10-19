import FractionalDimension.AmbientCentralParity

open scoped BigOperators
namespace ConductorTower20261016.CentralParity20261016
open ConductorTower20261016 FractionalDimension.ConductorRestriction
noncomputable section

def PoincareAt (n:ℕ) (g:ℝ) : Prop :=
  ∀f:G n→ℝ, (∑x,f x)=0 → g*normSq f≤energy (reducedList n) f

theorem poincareAt_mono {n:ℕ} {g h:ℝ} (hgh:g≤h) (hh:PoincareAt n h) : PoincareAt n g := by
  intro f hf
  exact (mul_le_mul_of_nonneg_right hgh (normSq_nonneg f)).trans (hh f hf)

/-- The finite prefix is DISCHARGED using genuine fixed-level Poincare theorems,
not supplied as an additional certificate. Includes level zero. -/
theorem actual_finite_prefix_gap (M:ℕ) :
    ∃g:ℝ, 0<g ∧ ∀n:ℕ, n<M → PoincareAt n g := by
  induction M with
  | zero => exact ⟨1,by norm_num,fun n hn => by omega⟩
  | succ M ih =>
    obtain ⟨g,hg,hprefix⟩ := ih
    obtain ⟨h,hh,hlevel⟩ := fixed_base_poincare M
    refine ⟨min g h,lt_min hg hh,?_⟩
    intro n hn
    by_cases hlt:n<M
    · exact poincareAt_mono (min_le_left g h) (hprefix n hlt)
    · have he:n=M := by omega
      subst n
      exact poincareAt_mono (min_le_right g h) hlevel

/-- A uniform tail gap plus the already PROVED actual finite-level estimates
implies one common gap over every level; all constants precede all functions. -/
theorem uniform_ambient_poincare_from_tail (M:ℕ) (g:ℝ) (hg:0<g)
    (htail:∀n:ℕ, M≤n → PoincareAt n g) :
    ∃δ:ℝ, 0<δ ∧ ∀n:ℕ, PoincareAt n δ := by
  obtain ⟨h,hh,hprefix⟩ := actual_finite_prefix_gap M
  refine ⟨min g h,lt_min hg hh,?_⟩
  intro n
  by_cases hn:M≤n
  · exact poincareAt_mono (min_le_left g h) (htail n hn)
  · exact poincareAt_mono (min_le_right g h) (hprefix n (by omega))

/-- The only remaining analytic input is a positive uniform tail estimate on
ACTUAL CENTRAL-EVEN mean-zero functions. Odd functions and every finite-prefix
level are handled by the proven algebraic/finite-group statements. -/
theorem uniform_ambient_poincare_from_even_tail (M:ℕ) (g:ℝ) (hg:0<g)
    (hEvenTail:∀n:ℕ, M≤n → ∀f:G n→ℝ, (∀x,f (-x)=f x) → (∑x,f x)=0 →
      g*normSq f≤energy (reducedList n) f) :
    ∃δ:ℝ, 0<δ ∧ ∀n:ℕ, ∀f:G n→ℝ, (∑x,f x)=0 →
      δ*normSq f≤energy (reducedList n) f := by
  apply uniform_ambient_poincare_from_tail M (min g (2/5)) (lt_min hg (by norm_num))
  intro n hn f hf
  exact ambient_poincare_from_even n g (hEvenTail n hn) f hf

end
end ConductorTower20261016.CentralParity20261016
