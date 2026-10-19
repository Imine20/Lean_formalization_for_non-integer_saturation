import InitialGap.PrincipalGradientHilbertForm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

noncomputable section

namespace Auxiliary.HilbertWeakCompactness20261016

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz identification, with the weak-star topology on its codomain. -/
def weakRiesz (x : H) : WeakDual ℝ H :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)

@[simp] theorem weakRiesz_apply (x y : H) : weakRiesz H x y = inner ℝ x y := rfl

theorem weakRiesz_injective : Function.Injective (weakRiesz H) :=
  StrongDual.toWeakDual.injective.comp (InnerProductSpace.toDual ℝ H).injective

theorem weakRiesz_surjective : Function.Surjective (weakRiesz H) :=
  StrongDual.toWeakDual.surjective.comp (InnerProductSpace.toDual ℝ H).surjective

/-- Riesz transports the actual norm ball exactly to the dual norm ball. -/
theorem weakRiesz_image_closedBall (x : H) (r : ℝ) :
    weakRiesz H '' Metric.closedBall x r =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ H x) r := by
  change (StrongDual.toWeakDual ∘ InnerProductSpace.toDual ℝ H) '' _ = _
  rw [Set.image_comp, (InnerProductSpace.toDual ℝ H).image_closedBall]
  ext f
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact hφ
  · intro hf
    exact ⟨WeakDual.toStrongDual f, hf, rfl⟩

/-- Banach-Alaoglu gives weak compactness, without a sequential compactness claim. -/
theorem isCompact_weakRiesz_closedBall (x : H) (r : ℝ) :
    IsCompact (weakRiesz H '' Metric.closedBall x r) := by
  rw [weakRiesz_image_closedBall]
  exact WeakDual.isCompact_closedBall ℝ (InnerProductSpace.toDual ℝ H x) r

end Auxiliary.HilbertWeakCompactness20261016

namespace InitialGap.PrincipalWeakCompactness20261016

open PrincipalGradientHilbertForm20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

abbrev weakRiesz := Auxiliary.HilbertWeakCompactness20261016.weakRiesz (HilbertDomain N)

@[simp] theorem weakRiesz_apply (x y : HilbertDomain N) :
    weakRiesz N x y = inner ℝ x y := rfl

/-- Actual complete principal-quotient form-domain balls are weakly compact. -/
theorem isCompact_weakRiesz_closedBall (x : HilbertDomain N) (r : ℝ) :
    IsCompact (weakRiesz N '' Metric.closedBall x r) :=
  Auxiliary.HilbertWeakCompactness20261016.isCompact_weakRiesz_closedBall (HilbertDomain N) x r

end InitialGap.PrincipalWeakCompactness20261016
