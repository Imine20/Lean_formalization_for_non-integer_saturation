import InitialGap.PrincipalLocalCharts
import Mathlib.Topology.IsLocalHomeomorph

open UpperHalfPlane Topology
namespace InitialGap.PrincipalLocalHomeomorphism20261016
open AnalyticDensity20261016 PrincipalLocalCharts20261016
noncomputable section

/-- The actual orbit projection is continuous and open at EVERY level. -/
theorem principalProjection_openQuotient (N : ℕ) :
    IsOpenQuotientMap (principalProjection N) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Genuine local coordinates follow from actual freeness and the proved
finite compact transporters, with no chart certificate premise. -/
theorem principalProjection_localHomeomorph (N : ℕ) (hN : 3 ≤ N) :
    IsLocalHomeomorph (principalProjection N) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hU,hx,hinj⟩ := principalProjection_locally_injective N hN x
  refine ⟨U,hU.mem_nhds hx,?_⟩
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (principalProjection_openQuotient N).continuous.comp continuous_subtype_val
  · exact Set.injOn_iff_injective.mp hinj
  · exact (principalProjection_openQuotient N).isOpenMap.restrict hU

/-- Every point of the ACTUAL quotient has a chart into the actual upper half
plane whose inverse is exactly the original projection, on the whole space. -/
theorem exists_principal_chart (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    ∃ e : OpenPartialHomeomorph (PrincipalSurface N) ℍ,
      q ∈ e.source ∧ ∀ z : ℍ, e.symm z = principalProjection N z := by
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨e,hx,he⟩ := principalProjection_localHomeomorph N hN x
  refine ⟨e.symm,?_,?_⟩
  · change principalProjection N x ∈ e.target
    rw [he]
    exact e.map_source hx
  · intro z
    exact (congrFun he z).symm

/-- A chosen actual chart, not a supplied certificate. -/
def principalChart (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    OpenPartialHomeomorph (PrincipalSurface N) ℍ :=
  Classical.choose (exists_principal_chart N hN q)

theorem mem_principalChart_source (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    q ∈ (principalChart N hN q).source :=
  (Classical.choose_spec (exists_principal_chart N hN q)).1

theorem principalChart_inverse (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) (z : ℍ) :
    (principalChart N hN q).symm z = principalProjection N z :=
  (Classical.choose_spec (exists_principal_chart N hN q)).2 z

end
end InitialGap.PrincipalLocalHomeomorphism20261016
