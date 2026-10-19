import FractionalDimension.HalfLevelCoordinates
import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.Complex.Basic

namespace FractionalDimension.ConductorRestriction
open Matrix
open scoped MatrixGroups
abbrev G (n : ℕ) := SL(2, ZMod (3^n))

def ringReduction {m n : ℕ} (hmn : m ≤ n) : ZMod (3^n) →+* ZMod (3^m) :=
  ZMod.castHom (pow_dvd_pow 3 hmn) _

def reduction {m n : ℕ} (hmn : m ≤ n) : G n →* G m :=
  SpecialLinearGroup.map (ringReduction hmn)

theorem reduction_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (g : G n) :
    reduction hlm (reduction hmn g) = reduction (hlm.trans hmn) g := by
  have hc : (ringReduction hlm).comp (ringReduction hmn) = ringReduction (hlm.trans hmn) :=
    Subsingleton.elim _ _
  ext i j
  exact congrArg (fun f : ZMod (3^n) →+* ZMod (3^l) => f (g i j)) hc

/-- Actual nontrivial last-kernel action for a genuine Mathlib complex representation. -/
def NewConductor {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ)
    (ρ : Representation ℂ (G n) V) : Prop :=
  ∃ g : G n, reduction (Nat.sub_le n 1) g = 1 ∧ ρ g ≠ 1

/-- Last-kernel nontriviality persists on the actual half-level subgroup. -/
theorem nontrivial_on_half {V : Type*} [AddCommGroup V] [Module ℂ V]
    (l k : ℕ) (hk : 1 ≤ k) (ρ : Representation ℂ (G (l+k)) V)
    (hρ : NewConductor (l+k) ρ) :
    ∃ g : HalfLevelKernel.K l k, ρ g.1 ≠ 1 := by
  obtain ⟨g,hg,hne⟩ := hρ
  have hl : l ≤ l+k-1 := by omega
  have hh := congrArg (reduction hl) hg
  rw [reduction_comp, map_one] at hh
  refine ⟨⟨g, ?_⟩, hne⟩
  change SpecialLinearGroup.map (HalfLevelKernel.reduction l k) g = 1
  have he : HalfLevelKernel.reduction l k = ringReduction (by omega : l ≤ l+k) :=
    Subsingleton.elim _ _
  rw [he]
  exact hh
end FractionalDimension.ConductorRestriction
