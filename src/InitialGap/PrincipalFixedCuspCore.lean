import InitialGap.PrincipalCanonicalStrip

/-! A compact head determined only by the principal level and the height.
The function-dependent endpoint in the Hardy proof does not occur here. -/
noncomputable section
open Set UpperHalfPlane Topology MeasureTheory
namespace InitialGap.PrincipalFixedCuspCore20261016
open AnalyticDensity20261016 PrincipalSheetHardy20261016
open PrincipalCanonicalStrip20261016 PrincipalComplexAtlas20261016
open PrincipalLocalHomeomorphism20261016 PrincipalProperAction20261016

def fdHead (Y : ℝ) : Set ℍ := {z | z ∈ ModularGroup.fd ∧ z.im ≤ 2*Y}

lemma fdHead_isClosed (Y : ℝ) : IsClosed (fdHead Y) := by
  exact ((isClosed_le continuous_const
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)).inter
    (isClosed_le UpperHalfPlane.continuous_im continuous_const)

lemma halfPlane_strip_box_compact (b : ℝ) :
    IsCompact ((fun p : ℝ × ℝ => UpperHalfPlane.ofComplex (stripCoordinate p)) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (1/2 : ℝ) b)) := by
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  intro p hp
  have hy : 0 < (stripCoordinate p).im := by
    rw [stripCoordinate_im]
    linarith [hp.2.1]
  have ht : stripCoordinate p ∈ complexCoordinate.target := by
    rw [complexCoordinate_target]
    exact ⟨UpperHalfPlane.mk (stripCoordinate p) hy, rfl⟩
  exact ((complexCoordinate.symm.continuousAt ht).comp
    stripCoordinate_continuous.continuousAt).continuousWithinAt

lemma fdHead_compact (Y : ℝ) : IsCompact (fdHead Y) := by
  apply (halfPlane_strip_box_compact (2*Y)).of_isClosed_subset (fdHead_isClosed Y)
  intro z hz
  have hh := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz.1
  have hy : (1/2 : ℝ) ≤ z.im := by nlinarith [z.im_pos]
  refine ⟨(z.re+1/2,z.im), ⟨?_, hy, hz.2⟩, ?_⟩
  · have hb := abs_le.mp hz.1.2
    constructor <;> linarith
  · have he : stripCoordinate (z.re+1/2,z.im) = (z : ℂ) := by
      apply Complex.ext <;> simp [stripCoordinate]
    change UpperHalfPlane.ofComplex (stripCoordinate (z.re+1/2,z.im)) = z
    rw [he, UpperHalfPlane.ofComplex_apply]

/-- The actual finite union of original sheet images, before any scalar function. -/
def fixedCuspCore (N : ℕ) [NeZero N] (Y : ℝ) : Set (PrincipalSurface N) :=
  ⋃ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N, bundleMap N c.out '' fdHead Y

lemma bundleMap_continuous (N : ℕ) (g : IntegralGroup) : Continuous (bundleMap N g) := by
  exact (principalProjection_openQuotient N).continuous.comp (integral_action_continuous g⁻¹)

lemma fixedCuspCore_compact (N : ℕ) [NeZero N] (Y : ℝ) :
    IsCompact (fixedCuspCore N Y) := by
  apply isCompact_iUnion
  intro c
  exact (fdHead_compact Y).image (bundleMap_continuous N c.out)

lemma fixedCuspCore_measurable (N : ℕ) [NeZero N] (Y : ℝ) :
    MeasurableSet (fixedCuspCore N Y) := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  letI : BorelSpace (PrincipalSurface N) :=
    PrincipalChartMeasure20261016.principalSurface_borelSpace N
  exact (fixedCuspCore_compact N Y).isClosed.measurableSet

lemma bundle_head_mem_fixedCuspCore (N : ℕ) [NeZero N] (Y : ℝ)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (z : ℍ)
    (hz : z ∈ ModularGroup.fd) (hy : z.im ≤ 2*Y) :
    bundleMap N c.out z ∈ fixedCuspCore N Y := by
  exact mem_iUnion.mpr ⟨c, ⟨z, ⟨hz,hy⟩,rfl⟩⟩

lemma outside_fixedCuspCore_height (N : ℕ) [NeZero N] (Y : ℝ)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (z : ℍ)
    (hz : z ∈ ModularGroup.fd) (hq : bundleMap N c.out z ∉ fixedCuspCore N Y) :
    2*Y < z.im := by
  exact lt_of_not_ge (fun hy => hq (bundle_head_mem_fixedCuspCore N Y c z hz hy))

end InitialGap.PrincipalFixedCuspCore20261016
