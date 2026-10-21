import InitialGap.AmbientEquivariance

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.CompactContinuation20261016
open AnalyticDensity20261016 PositiveKernel20261016 RadialRows20261016
open SharpKernelCount20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

/-- A closed compact part of the actual closed modular cell. -/
def compactBase (D : ℝ) : Set ℍ := ModularGroup.fd ∩ Metric.closedBall I D

lemma compactBase_isCompact (D : ℝ) : IsCompact (compactBase D) := by
  apply (isCompact_closedBall I D).inter_left
  exact (isClosed_le continuous_const
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)

lemma compactBase_measurable (D : ℝ) : MeasurableSet (compactBase D) :=
  (compactBase_isCompact D).isClosed.measurableSet

lemma compactBase_dist {D : ℝ} {z : ℍ} (hz : z ∈ compactBase D) : dist I z ≤ D := by
  simpa only [Metric.mem_closedBall, dist_comm] using hz.2

lemma compactBase_area_le_two (D : ℝ) : halfPlaneArea (compactBase D) ≤ 2 :=
  (measure_mono Set.inter_subset_left).trans modular_area_le_two

lemma compactBase_area_ne_top (D : ℝ) : halfPlaneArea (compactBase D) ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (compactBase_area_le_two D)

/-- All actual cosets, each with its actual inverse-action map. Closed cells
may overlap. No disjointness or quotient-indicator identification is asserted. -/
def compactBundleMeasure (N : ℕ) [NeZero N] (D : ℝ) : Measure (PrincipalSurface N) :=
  (1/2 : ℝ≥0∞) • ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
    (halfPlaneArea.restrict (compactBase D)).map (bundleMap N c.out)

/-- The truncated version of the actual principal bundle integration formula. -/
theorem compactBundle_lintegral (N : ℕ) [NeZero N] (D : ℝ)
    (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂compactBundleMeasure N D =
      (1/2 : ℝ≥0∞) * ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ z in compactBase D, F (bundleMap N c.out z) ∂halfPlaneArea := by
  rw [compactBundleMeasure, lintegral_smul_measure, lintegral_finset_sum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  exact lintegral_map hF (bundleMap_measurable N c.out)

theorem compactBundle_mass (N : ℕ) [NeZero N] (D : ℝ) :
    compactBundleMeasure N D Set.univ =
      (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
        halfPlaneArea (compactBase D) := by
  simpa [mul_assoc] using compactBundle_lintegral N D (fun _ => 1) measurable_const

theorem compactBundle_mass_ne_top (N : ℕ) [NeZero N] (D : ℝ) :
    compactBundleMeasure N D Set.univ ≠ ⊤ := by
  rw [compactBundle_mass]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (by simp)) (compactBase_area_ne_top D)

/-- The exact finite-bundle truncated diagonal integral, with no choice of a
base-orbit representative. Every summand is evaluated on the actual lifted sheet. -/
def compactBundleDiagonal (N : ℕ) [NeZero N] (D R : ℝ) : ℝ≥0∞ :=
  (1/2 : ℝ≥0∞) * ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
    ∫⁻ z in compactBase D, overlap N R (c.out⁻¹ • z) (c.out⁻¹ • z) ∂halfPlaneArea

theorem compactBundleDiagonal_eq (N : ℕ) [NeZero N] (D R : ℝ) :
    compactBundleDiagonal N D R =
      (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
        ∫⁻ z in compactBase D, overlap N R z z ∂halfPlaneArea := by
  unfold compactBundleDiagonal
  simp_rw [overlap_ambient]
  simp [mul_assoc]

/-- The constant is selected before the level and radius. The area is the
actual compact-base area, and the arithmetic index remains explicit. -/
theorem actual_compact_bundle_diagonal (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ R : ℝ, 0 ≤ R →
      compactBundleDiagonal N D R ≤
        (1/2 : ℝ≥0∞) * Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) *
          halfPlaneArea (compactBase D) *
          ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ))) := by
  obtain ⟨C,hC,hbound⟩ := actual_compact_arithmetic_diagonal D hD ε hε
  refine ⟨C,hC,?_⟩
  intro N _ hN R hR
  rw [compactBundleDiagonal_eq, mul_assoc _ (halfPlaneArea _) _]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∫⁻ z in compactBase D,
        ENNReal.ofReal (C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ)))
        ∂halfPlaneArea := by
      apply setLIntegral_mono' (compactBase_measurable D)
      intro z hz
      rw [← ENNReal.ofReal_toReal (overlap_ne_top N hR z z)]
      exact ENNReal.ofReal_le_ofReal (hbound N hN R hR z (compactBase_dist hz))
    _ = _ := by simp [mul_comm]

end
end InitialGap.CompactContinuation20261016
