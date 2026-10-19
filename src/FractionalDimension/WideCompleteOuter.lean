import FractionalDimension.WideFiniteBlock

namespace FractionalDimension.WideCompleteOuter
open scoped BigOperators
open WideReplacement WideCompression
noncomputable section
variable {D K : Type*} [Group D] [Fintype D] [Fintype K]

/-- Complete outer graph with loops, using translation labels rather than swap labels. -/
def rotation : OuterRotation D D where
  neighbor x d := d * x
  inverse := Equiv.inv D
  inverse_involutive := inv_inv
  reverse x d := by simp

/-- The proposed swap cannot have a vertex-independent inverse label unless the
vertex set has only one element. -/
theorem swap_obstruction {X : Type*} (R : OuterRotation X X)
    (h : ∀ x d, R.neighbor x d = d) : Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  have hx := R.reverse x x
  have hy := R.reverse y x
  simp only [h] at hx hy
  exact hx.symm.trans hy

/-- Every translation label occurs once, including the identity loop. -/
theorem adjacency_eq_projection :
    baseAdjacency (K := K) (rotation (D := D)) = baseProjection := by
  ext v p
  change (Fintype.card D : ℝ)⁻¹ * (∑ d : D, v (d * p.1, p.2)) =
    (Fintype.card D : ℝ)⁻¹ * ∑ x : D, v (x,p.2)
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight p.1) (fun x => v (x,p.2))

theorem adjacency_error_zero :
    ‖baseAdjacency (K := K) (rotation (D := D)) - baseProjection‖ = 0 := by
  rw [adjacency_eq_projection, sub_self, norm_zero]

end
end FractionalDimension.WideCompleteOuter
