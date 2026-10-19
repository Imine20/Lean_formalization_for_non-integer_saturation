import InitialGap.PrincipalChartMeasure
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Actual complex coordinate charts on the original principal quotient.
The old quotient topology, measurable structure and canonical measure are
retained. The charts and local compactness are constructed, not supplied. -/
open UpperHalfPlane Topology
namespace InitialGap.PrincipalComplexAtlas20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
noncomputable section

/-- The actual open complex embedding of the upper half-plane. -/
def complexCoordinate : OpenPartialHomeomorph ℍ ℂ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℍ → ℂ)

@[simp] lemma complexCoordinate_apply (z : ℍ) : complexCoordinate z = (z : ℂ) := rfl

@[simp] lemma complexCoordinate_source : complexCoordinate.source = Set.univ := by
  simp [complexCoordinate]

@[simp] lemma complexCoordinate_target :
    complexCoordinate.target = Set.range ((↑) : ℍ → ℂ) := by
  simp [complexCoordinate]

@[simp] lemma complexCoordinate_symm_coe (z : ℍ) :
    complexCoordinate.symm (z : ℂ) = z := by
  change UpperHalfPlane.ofComplex (z : ℂ) = z
  exact UpperHalfPlane.ofComplex_apply z

lemma complexCoordinate_right_inv (z : ℂ) (hz : z ∈ complexCoordinate.target) :
    ((complexCoordinate.symm z : ℍ) : ℂ) = z := by
  simpa only [complexCoordinate_apply] using complexCoordinate.right_inv hz

/-- Compose the actual quotient chart with the actual open complex embedding. -/
def complexChart (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    OpenPartialHomeomorph (PrincipalSurface N) ℂ :=
  (principalChart N hN q).trans complexCoordinate

@[simp] lemma complexChart_source (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    (complexChart N hN q).source = (principalChart N hN q).source := by
  simp [complexChart]

lemma complexChart_target (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    (complexChart N hN q).target =
      complexCoordinate.target ∩ complexCoordinate.symm ⁻¹' (principalChart N hN q).target :=
  OpenPartialHomeomorph.trans_target _ _

@[simp] lemma complexChart_apply (N : ℕ) (hN : 3 ≤ N) (q x : PrincipalSurface N) :
    complexChart N hN q x = ((principalChart N hN q x : ℍ) : ℂ) := rfl

@[simp] lemma complexChart_symm_apply (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) (z : ℂ) :
    (complexChart N hN q).symm z = (principalChart N hN q).symm (complexCoordinate.symm z) := rfl

/-- The inverse is exactly the ORIGINAL quotient projection after the complex
upper-half-plane section. This is not an alternate quotient realization. -/
theorem complexChart_inverse_projection (N : ℕ) (hN : 3 ≤ N)
    (q : PrincipalSurface N) (z : ℂ) :
    (complexChart N hN q).symm z = principalProjection N (complexCoordinate.symm z) := by
  rw [complexChart_symm_apply,principalChart_inverse]

lemma complexChart_target_im_pos (N : ℕ) (hN : 3 ≤ N)
    (q : PrincipalSurface N) (z : ℂ) (hz : z ∈ (complexChart N hN q).target) :
    0 < z.im := by
  have h : z ∈ complexCoordinate.target ∧
      complexCoordinate.symm z ∈ (principalChart N hN q).target := by
    simpa only [complexChart_target,Set.mem_inter_iff,Set.mem_preimage] using hz
  rw [← complexCoordinate_right_inv z h.1]
  exact (complexCoordinate.symm z).im_pos

lemma mem_complexChart_source (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    q ∈ (complexChart N hN q).source := by
  rw [complexChart_source]
  exact mem_principalChart_source N hN q

/-- The actual covering atlas consists of these derived complex charts. -/
def principalComplexChartedSpace (N : ℕ) (hN : 3 ≤ N) :
    ChartedSpace ℂ (PrincipalSurface N) where
  atlas := Set.range (complexChart N hN)
  chartAt := complexChart N hN
  mem_chart_source := mem_complexChart_source N hN
  chart_mem_atlas q := ⟨q,rfl⟩

instance instPrincipalComplexChartedSpace (N : ℕ) [hN : Fact (3 ≤ N)] :
    ChartedSpace ℂ (PrincipalSurface N) := principalComplexChartedSpace N hN.out

/-- Actual local compactness follows from the derived atlas. -/
theorem principalSurface_locallyCompact (N : ℕ) (hN : 3 ≤ N) :
    LocallyCompactSpace (PrincipalSurface N) := by
  letI := principalComplexChartedSpace N hN
  exact ChartedSpace.locallyCompactSpace (H := ℂ) (PrincipalSurface N)

instance instPrincipalLocallyCompact (N : ℕ) [hN : Fact (3 ≤ N)] :
    LocallyCompactSpace (PrincipalSurface N) := principalSurface_locallyCompact N hN.out

end
end InitialGap.PrincipalComplexAtlas20261016
