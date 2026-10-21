import InitialGap.OrbitCount

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

/-- A uniform bound computed from an actual finite displacement set. -/
def rowBound (N : ℕ) (R : ℝ) (z : ℍ) : ℕ :=
  {h : CongruenceSubgroup.Gamma N | dist z (h • z) ≤ 4*(R+1)}.ncard

lemma periodCutoff_eq_count (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    periodKernel N (cutoffSeed R) z w =
      ({h : CongruenceSubgroup.Gamma N | pointPair z (h • w) ≤ R}.ncard : ℝ≥0∞) := by
  let s := {h : CongruenceSubgroup.Gamma N | pointPair z (h • w) ≤ R}
  have hs : s.Finite := (uniform_cutoff_count N hR z w).1
  unfold periodKernel
  rw [tsum_eq_sum (s := hs.toFinset) (fun h hh => by
    have hn : ¬pointPair z (h • w) ≤ R := by simpa [s] using hh
    simp [cutoffSeed, radialSeed, hn])]
  rw [Set.ncard_eq_toFinset_card s hs]
  have he (h) (hh : h ∈ hs.toFinset) : cutoffSeed R z (h • w) = 1 := by
    have hm : pointPair z (h • w) ≤ R := hs.mem_toFinset.mp hh
    simp [cutoffSeed, radialSeed, hm]
  simp only [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_id]

lemma periodCutoff_le (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    periodKernel N (cutoffSeed R) z w ≤ rowBound N R z := by
  rw [periodCutoff_eq_count N hR]
  exact_mod_cast (uniform_cutoff_count N hR z w).2

lemma automorphicCutoff_le (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z : ℍ)
    (q : PrincipalSurface N) :
    automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
      (principalProjection N z) q ≤ rowBound N R z := by
  induction q using Quotient.inductionOn with | h w =>
    exact periodCutoff_le N hR z w

lemma automorphicCutoff_ne_top (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z : ℍ)
    (q : PrincipalSurface N) :
    automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
      (principalProjection N z) q ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (automorphicCutoff_le N hR z q)

/-- Real-valued actual radial row, with finiteness proved above rather than assumed. -/
def realRow (N : ℕ) (R : ℝ) (z : ℍ) (q : PrincipalSurface N) : ℝ :=
  (automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
    (principalProjection N z) q).toReal

lemma realRow_measurable (N : ℕ) (R : ℝ) (z : ℍ) : Measurable (realRow N R z) :=
  (automorphicKernel_section_measurable N _ _ (cutoffSeed_measurable R) _).ennreal_toReal

lemma ofReal_realRow (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z : ℍ) (q : PrincipalSurface N) :
    ENNReal.ofReal (realRow N R z q) =
      automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
        (principalProjection N z) q :=
  ENNReal.ofReal_toReal (automorphicCutoff_ne_top N hR z q)

lemma realRow_bounds (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (z : ℍ) (q : PrincipalSurface N) :
    0 ≤ realRow N R z q ∧ realRow N R z q ≤ rowBound N R z := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hh := (ENNReal.toReal_le_toReal (automorphicCutoff_ne_top N hR z q)
    (by simp : (rowBound N R z : ℝ≥0∞) ≠ ⊤)).mpr (automorphicCutoff_le N hR z q)
  simpa only [realRow, ENNReal.toReal_natCast] using hh

/-- The actual cutoff row belongs to every finite Lp, in particular L2. -/
theorem realRow_memLp (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (z : ℍ)
    (p : ℝ≥0∞) : MemLp (realRow N R z) p (principalBundleMeasure N) := by
  letI : IsFiniteMeasure (principalBundleMeasure N) :=
    ⟨principal_mass_finite N⟩
  apply memLp_of_bounded (a := 0) (b := rowBound N R z)
    (Filter.Eventually.of_forall (realRow_bounds N hR z))
    (realRow_measurable N R z).aestronglyMeasurable

end
end InitialGap.RadialRows20261016
