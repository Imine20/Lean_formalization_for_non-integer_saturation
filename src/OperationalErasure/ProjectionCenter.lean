import OperationalErasure.DensitySpan

/-! An elementary exact center calculation for a finite projection corner.
The projection may be zero. A single genuine nonzero column, when it exists,
replaces any supplied basis, dimension, normalized-state or KL certificate. -/
namespace OperationalErasure
open scoped BigOperators Matrix
noncomputable section

/-- Commuting with every actual code-corner matrix forces scalar action on the
projection range. This is an intermediate matrix-algebra theorem; its commutation
premise is to be derived from erasure restoration in the final necessity theorem. -/
theorem scalar_on_projection_of_commutes {α : Type*} [Fintype α] [DecidableEq α]
    (Q M : Matrix α α ℂ) (hself : Q.conjTranspose = Q) (hid : Q * Q = Q)
    (hcomm : ∀ X : Matrix α α ℂ, Q * X * Q = X → M * X = X * M) :
    ∃ c : ℂ, Q * M * Q = c • Q := by
  classical
  by_cases hz : Q = 0
  · exact ⟨0, by simp only [hz, Matrix.zero_mul, Matrix.mul_zero, zero_smul]⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hz (Matrix.ext hn)
  let v : α → ℂ := fun i => Q i j₀
  have hv : Q *ᵥ v = v := by
    funext i
    exact congrArg (fun A : Matrix α α ℂ => A i j₀) hid
  have hrow : star v ᵥ* Q = star v := by
    simpa only [hself, star_star, hv] using Matrix.vecMul_conjTranspose Q (star v)
  have hden : star (v i₀) ≠ 0 := by
    simpa only [v, ne_eq, star_eq_zero] using hij
  let c : ℂ := (star v ᵥ* M) i₀ / star (v i₀)
  have hscalar (u : α → ℂ) (hu : Q *ᵥ u = u) : M *ᵥ u = c • u := by
    let X := Matrix.vecMulVec u (star v)
    have hX : Q * X * Q = X := by
      simp only [X, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hu, hrow]
    have he := hcomm X hX
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at he
    funext i
    have hi := congrArg (fun A : Matrix α α ℂ => A i i₀) he
    change (M *ᵥ u) i * star (v i₀) = u i * (star v ᵥ* M) i₀ at hi
    change (M *ᵥ u) i = c * u i
    calc
      (M *ᵥ u) i = (u i * (star v ᵥ* M) i₀) / star (v i₀) :=
        (eq_div_iff hden).mpr hi
      _ = c * u i := by dsimp [c]; ring
  have hMQ : M * Q = c • Q := by
    ext i j
    have hu : Q *ᵥ (fun k => Q k j) = (fun k => Q k j) := by
      funext k
      exact congrArg (fun A : Matrix α α ℂ => A k j) hid
    exact congrFun (hscalar (fun k => Q k j) hu) i
  refine ⟨c, ?_⟩
  calc
    Q * M * Q = Q * (M * Q) := Matrix.mul_assoc _ _ _
    _ = Q * (c • Q) := congrArg (fun A => Q * A) hMQ
    _ = c • Q := by rw [Matrix.mul_smul, hid]

end
end OperationalErasure
