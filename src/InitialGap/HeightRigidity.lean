import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace InitialGap
/-- Imaginary-coordinate formula for a real Möbius transformation. -/
noncomputable def transformedHeight (c d x y : ℝ) : ℝ :=
  y / ((c*x+d)^2 + (c*y)^2)

/-- Two arbitrary positive heights have a common image under suitable horizontal
translations followed by a transformation with lower-left entry c ≠ 0. -/
theorem common_height {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    ∃ x t : ℝ, transformedHeight c d x y = transformedHeight c d t z := by
  let x := (Real.sqrt (c^2*y*(z+1)) - d) / c
  let t := (Real.sqrt (c^2*z*(y+1)) - d) / c
  have hx : c*x+d = Real.sqrt (c^2*y*(z+1)) := by dsimp [x]; field_simp; ring
  have ht : c*t+d = Real.sqrt (c^2*z*(y+1)) := by dsimp [t]; field_simp; ring
  have hxy : 0 ≤ c^2*y*(z+1) := mul_nonneg (mul_nonneg (sq_nonneg _) hy.le) (by linarith)
  have htz : 0 ≤ c^2*z*(y+1) := mul_nonneg (mul_nonneg (sq_nonneg _) hz.le) (by linarith)
  have he (r s : ℝ) : c^2*r*(s+1)+(c*r)^2 = c^2*r*(r+s+1) := by ring
  refine ⟨x,t,?_⟩
  simp only [transformedHeight, hx, ht, Real.sq_sqrt hxy, Real.sq_sqrt htz, he]
  have hsum : y+z+1 ≠ 0 := by positivity
  have hsum' : z+y+1 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Real-place case of Bruggeman–Miatello (1998), Lemma 3.1.
No eigenfunction, regularity, or spectral estimate is assumed. -/
theorem height_invariant_constant {A : Type*} (f : ℝ → A) {c : ℝ}
    (hc : c ≠ 0) (d : ℝ)
    (hinv : ∀ x y : ℝ, 0 < y → f (transformedHeight c d x y) = f y)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : f y = f z := by
  obtain ⟨x,t,h⟩ := common_height hc d hy hz
  calc
    f y = f (transformedHeight c d x y) := (hinv x y hy).symm
    _ = f (transformedHeight c d t z) := congrArg f h
    _ = f z := hinv t z hz

/-- The lower unipotent [[1,0],[N,1]] belongs to the actual principal
congruence subgroup. Here is its height-rigidity consequence for every N > 0. -/
theorem principal_height_invariant_constant {A : Type*} (f : ℝ → A)
    (N : ℕ) (hN : 0 < N)
    (hinv : ∀ x y : ℝ, 0 < y → f (transformedHeight N 1 x y) = f y)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : f y = f z :=
  height_invariant_constant f (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) 1 hinv hy hz
end InitialGap
