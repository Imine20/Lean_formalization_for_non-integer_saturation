import InitialGap.PrincipalFixedCuspCore
import InitialGap.PrincipalActualCutoffTransport

noncomputable section
open Set Metric Topology MeasureTheory UpperHalfPlane
namespace Auxiliary.QuotientCompact20261016
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalComplexAtlas20261016
open InitialGap.PrincipalFixedCuspCore20261016

/-- Radii are chosen inside the target of the derived original quotient chart. -/
theorem exists_chart_bump (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    ∃ χ : ContDiffBump (complexChart N hN q q),
      closedBall (complexChart N hN q q) χ.rOut ⊆ (complexChart N hN q).target := by
  have ht := (complexChart N hN q).map_source (mem_complexChart_source N hN q)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((complexChart N hN q).open_target.mem_nhds ht)
  exact ⟨⟨r / 2, r, by positivity, by linarith⟩, hsub⟩

def chartBump (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    ContDiffBump (complexChart N hN q q) := (exists_chart_bump N hN q).choose

lemma chartBump_outer (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    closedBall (complexChart N hN q q) (chartBump N hN q).rOut ⊆
      (complexChart N hN q).target := (exists_chart_bump N hN q).choose_spec

/-- The inner ball, pulled back within the actual source. -/
def chartPatch (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) : Set (PrincipalSurface N) :=
  (complexChart N hN q).source ∩
    (complexChart N hN q) ⁻¹' ball (complexChart N hN q q) (chartBump N hN q).rIn

lemma chartPatch_open (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    IsOpen (chartPatch N hN q) := (complexChart N hN q).isOpen_inter_preimage isOpen_ball

lemma mem_chartPatch (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    q ∈ chartPatch N hN q :=
  ⟨mem_complexChart_source N hN q, mem_ball_self (chartBump N hN q).rIn_pos⟩

lemma chartBump_one_on_patch (N : ℕ) (hN : 3 ≤ N) (q x : PrincipalSurface N)
    (hx : x ∈ chartPatch N hN q) : chartBump N hN q (complexChart N hN q x) = 1 :=
  (chartBump N hN q).one_of_mem_closedBall (ball_subset_closedBall hx.2)

/-- A finite cover of the original fixed head, with cutoffs equal to one on its patches.
No scalar function enters the construction. -/
theorem fixedCore_finite_chart_cover (N : ℕ) [NeZero N] (hN : 3 ≤ N) (Y : ℝ) :
    ∃ s : Finset (PrincipalSurface N), fixedCuspCore N Y ⊆ ⋃ q ∈ s, chartPatch N hN q := by
  apply (fixedCuspCore_compact N Y).elim_finite_subcover (chartPatch N hN)
    (chartPatch_open N hN)
  intro x _
  exact mem_iUnion.mpr ⟨x, mem_chartPatch N hN x⟩

end Auxiliary.QuotientCompact20261016
