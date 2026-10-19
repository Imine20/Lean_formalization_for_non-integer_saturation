import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InitialGap
open scoped BigOperators
/-- The -I occurrence supplies a uniform bound on the odd subspace, with the
same degree-five normalization as the intended ambient generating list.
No expansion hypothesis is used. -/
theorem central_odd_energy {G : Type*} [Fintype G] [Group G]
    (s t c : G) (f : G → ℝ) (hodd : ∀ g, f (c*g) = -f g) :
    (2/5 : ℝ) * (Finset.univ.sum (fun g : G => (f g)^2)) ≤
      (1/10 : ℝ) * (Finset.univ.sum (fun g : G =>
        (f (s*g)-f g)^2 + (f (s⁻¹*g)-f g)^2 +
        (f (t*g)-f g)^2 + (f (t⁻¹*g)-f g)^2 + (f (c*g)-f g)^2)) := by
  have he : ∀ g : G, (4 : ℝ)*(f g)^2 ≤
        (f (s*g)-f g)^2 + (f (s⁻¹*g)-f g)^2 +
        (f (t*g)-f g)^2 + (f (t⁻¹*g)-f g)^2 + (f (c*g)-f g)^2 := by
    intro g
    rw [hodd]
    nlinarith [sq_nonneg (f (s*g)-f g), sq_nonneg (f (s⁻¹*g)-f g),
      sq_nonneg (f (t*g)-f g), sq_nonneg (f (t⁻¹*g)-f g)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => he g)
  rw [← Finset.mul_sum] at hs
  linarith
end InitialGap
