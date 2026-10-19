import GraphInterpolation.Periodization

namespace GraphInterpolation
open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups
noncomputable section

/-- The original finite group; no projective quotient or change of modulus. -/
abbrev OriginalGroup (n : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod (3^(n+1)))

/-- Actual reduction of integral matrices at the original modulus. -/
def originalReduction (n : ℕ) : IntegralGroup →* OriginalGroup n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (3^(n+1))))

/-- A locally finite, actual orbit sum for arbitrary original graph data. -/
def graphNumerator (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ) (z : ℍ) : ℝ :=
  ∑ᶠ g : IntegralGroup, rho (g • z) * f (originalReduction n g)

/-- This is a candidate only: no energy or lower-norm claim is built into the definition. -/
def graphLift (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ) (z : ℍ) : ℝ :=
  graphNumerator n rho f z / periodize rho z

theorem graphNumerator_automorphic (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (h : CongruenceSubgroup.Gamma (3^(n+1))) (z : ℍ) :
    graphNumerator n rho f (h • z) = graphNumerator n rho f z := by
  have hh : originalReduction n h.val = 1 := h.property
  change (∑ᶠ g : IntegralGroup, rho (g • (h.val • z)) * f (originalReduction n g)) = _
  simp only [← mul_smul]
  calc
    _ = ∑ᶠ g : IntegralGroup, rho ((g*h.val) • z) * f (originalReduction n (g*h.val)) := by
      apply finsum_congr
      intro g
      rw [map_mul, hh, mul_one]
    _ = _ := finsum_comp_equiv
      (f := fun g : IntegralGroup => rho (g • z) * f (originalReduction n g))
      (Equiv.mulRight h.val)

theorem graphLift_automorphic (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (h : CongruenceSubgroup.Gamma (3^(n+1))) (z : ℍ) :
    graphLift n rho f (h • z) = graphLift n rho f z := by
  have hi : periodize rho (h • z) = periodize rho z := periodize_invariant rho h.val z
  simp only [graphLift, graphNumerator_automorphic, hi]

/-- Descent to the actual original principal surface, not an abstract substitute. -/
def graphCandidate (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ) :
    PrincipalSurface (3^(n+1)) → ℝ :=
  Quotient.lift (graphLift n rho f) (by
    intro z w hzw
    obtain ⟨h, hh⟩ := (MulAction.mem_orbit_iff).mp hzw
    rw [← hh]
    exact graphLift_automorphic n rho f h w)

@[simp] theorem graphCandidate_projection (n : ℕ) (rho : ℍ → ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    graphCandidate n rho f (principalProjection (3^(n+1)) z) = graphLift n rho f z := rfl

end
end GraphInterpolation
