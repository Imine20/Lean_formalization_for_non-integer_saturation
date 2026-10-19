import InitialGap.RadialGeometry

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016
noncomputable section
open Classical

/-- Concrete entry bound for every actual integral matrix in a displacement ball. -/
theorem integral_entry_bound (D : ℝ) (g : IntegralGroup) (hg : dist I (g • I) ≤ D)
    (i j : Fin 2) : |(g i j : ℝ)| ≤ 2*Real.cosh D+1 := by
  have hc : Real.cosh (dist I (g • I)) ≤ Real.cosh D :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg,
      abs_of_nonneg (le_trans dist_nonneg hg)]; exact hg)
  rw [cosh_integral_I] at hc
  have hs : (g i j : ℝ)^2 ≤ 2*Real.cosh D := by
    fin_cases i <;> fin_cases j <;> dsimp <;>
      nlinarith [sq_nonneg (g 0 0 : ℝ), sq_nonneg (g 0 1 : ℝ),
        sq_nonneg (g 1 0 : ℝ), sq_nonneg (g 1 1 : ℝ)]
  have ha := sq_abs (g i j : ℝ)
  nlinarith [sq_nonneg (|(g i j : ℝ)|-1), Real.one_le_cosh D]

/-- Integer bounded entries give finiteness; no proper-action premise is supplied. -/
theorem integral_displacement_finite (D : ℝ) :
    {g : IntegralGroup | dist I (g • I) ≤ D}.Finite := by
  let B : ℤ := ⌈2*Real.cosh D+1⌉
  let box : Set ((Fin 2 × Fin 2) → ℤ) := Set.univ.pi (fun _ => Set.Icc (-B) B)
  have hb : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply Set.Finite.of_injOn (f := fun g : IntegralGroup => fun ij : Fin 2 × Fin 2 => g ij.1 ij.2) _ _ hb
  · intro g hg
    intro ij hij
    have hh := integral_entry_bound D g hg ij.1 ij.2
    have hc : (|(g ij.1 ij.2 : ℝ)| : ℝ) ≤ (B : ℝ) := hh.trans (Int.le_ceil _)
    have hcc := abs_le.mp hc
    constructor
    · exact_mod_cast hcc.1
    · exact_mod_cast hcc.2
  · intro g hg k hk he
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact congrFun he (i,j)

/-- Distance comparison at the actual basepoint, using the actual isometric action. -/
theorem displacement_at_I (g : IntegralGroup) (z : ℍ) :
    dist I (g • I) ≤ 2*dist I z + dist z (g • z) := by
  have h1 := dist_triangle I z (g • I)
  have h2 := dist_triangle z (g • z) (g • I)
  rw [integral_dist_invariant, dist_comm z I] at h2
  linarith

/-- Every principal displacement ball is finite, including its stabilizer at zero. -/
theorem principal_displacement_finite (N : ℕ) (z : ℍ) (D : ℝ) :
    {h : CongruenceSubgroup.Gamma N | dist z (h • z) ≤ D}.Finite := by
  apply Set.Finite.of_injOn (f := fun h : CongruenceSubgroup.Gamma N => h.val) _ _
    (integral_displacement_finite (2*dist I z+D))
  · intro h hh
    change dist z (h.val • z) ≤ D at hh
    exact (displacement_at_I h.val z).trans (by linarith)
  · intro h hh k hk he
    exact Subtype.ext he

lemma pointPair_sinh (z w : ℍ) : pointPair z w = Real.sinh (dist z w/2)^2 := by
  exact (UpperHalfPlane.dist_eq_iff_eq_sq_sinh (z := z) (w := w) dist_nonneg).mp rfl

lemma cutoff_dist_bound {R : ℝ} (hR : 0 ≤ R) (z w : ℍ)
    (h : pointPair z w ≤ R) : dist z w ≤ 2*(R+1) := by
  rw [pointPair_sinh] at h
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ dist z w/2 by positivity)
  nlinarith [sq_nonneg (Real.sinh (dist z w/2)-1)]

/-- Actual radial orbit finiteness for all N, hence in particular N≥3. -/
theorem principal_cutoff_finite (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    {h : CongruenceSubgroup.Gamma N | pointPair z (h • z) ≤ R}.Finite :=
  (principal_displacement_finite N z (2*(R+1))).subset
    (fun h hh => cutoff_dist_bound hR z (h • z) hh)

/-- Uniform count in the second coordinate, by a translated injection into one
actual finite displacement ball. The empty case needs no chosen orbit point. -/
theorem uniform_cutoff_count (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    {h : CongruenceSubgroup.Gamma N | pointPair z (h • w) ≤ R}.Finite ∧
    {h : CongruenceSubgroup.Gamma N | pointPair z (h • w) ≤ R}.ncard ≤
      {h : CongruenceSubgroup.Gamma N | dist z (h • z) ≤ 4*(R+1)}.ncard := by
  let s := {h : CongruenceSubgroup.Gamma N | pointPair z (h • w) ≤ R}
  let t := {h : CongruenceSubgroup.Gamma N | dist z (h • z) ≤ 4*(R+1)}
  have ht : t.Finite := principal_displacement_finite N z _
  by_cases hs : s.Nonempty
  · obtain ⟨h0, hh0⟩ := hs
    let f : CongruenceSubgroup.Gamma N → CongruenceSubgroup.Gamma N :=
      fun h => h*h0⁻¹
    have hm : Set.MapsTo f s t := by
      intro h hh
      have h1 := cutoff_dist_bound hR z (h • w) hh
      have h2 := cutoff_dist_bound hR z (h0 • w) hh0
      have hi := integral_dist_invariant h.val w (h0⁻¹ • z)
      change dist (h • w) (h • (h0⁻¹ • z)) = dist w (h0⁻¹ • z) at hi
      have hj := integral_dist_invariant h0.val w (h0⁻¹ • z)
      change dist (h0 • w) (h0 • (h0⁻¹ • z)) = dist w (h0⁻¹ • z) at hj
      rw [smul_inv_smul, dist_comm (h0 • w) z] at hj
      have hh' := dist_triangle z (h • w) (f h • z)
      change dist z ((h*h0⁻¹) • z) ≤ 4*(R+1)
      change dist z ((h*h0⁻¹) • z) ≤ _ at hh'
      rw [mul_smul, hi, ← hj] at hh'
      rw [mul_smul]
      linarith
    have hin : Set.InjOn f s := (Equiv.mulRight h0⁻¹).injective.injOn
    exact ⟨Set.Finite.of_injOn hm hin ht,
      Set.ncard_le_ncard_of_injOn f hm hin ht⟩
  · have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    change s.Finite ∧ s.ncard ≤ t.ncard
    rw [he]
    simp

end
end InitialGap.RadialRows20261016
