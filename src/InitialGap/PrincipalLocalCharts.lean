import InitialGap.PrincipalProperAction
import InitialGap.PrincipalFree

open UpperHalfPlane Topology
namespace InitialGap.PrincipalLocalCharts20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
open PrincipalProperAction20261016
noncomputable section
set_option maxHeartbeats 1000000

/-- Freeness and the proved proper action give actual disjoint open chart domains. -/
theorem exists_disjoint_neighborhood (N : ℕ) (hN : 3 ≤ N) (x : ℍ) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧
      ∀ g : CongruenceSubgroup.Gamma N, g ≠ 1 → Disjoint ((g • ·) '' U) U := by
  classical
  obtain ⟨K,hK,hKnhds⟩ := exists_compact_mem_nhds x
  obtain ⟨V0,hV0K,hV0open,hxV0⟩ := mem_nhds_iff.mp hKnhds
  let bad : Set (CongruenceSubgroup.Gamma N) := {g | (g • ·) '' K ∩ K ≠ ∅}
  have hfinite : bad.Finite := by
    simpa only [bad, Set.nonempty_iff_ne_empty] using
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
        (Γ := CongruenceSubgroup.Gamma N) hK hK)
  letI : Fintype bad := hfinite.fintype
  have hlocal (g : CongruenceSubgroup.Gamma N) :
      ∃ V : Set ℍ, IsOpen V ∧ x ∈ V ∧ (g ≠ 1 → Disjoint ((g • ·) '' V) V) := by
    by_cases hg : g = 1
    · exact ⟨Set.univ,isOpen_univ,Set.mem_univ x,fun hn => False.elim (hn hg)⟩
    have hneq : g • x ≠ x := by
      intro he
      exact hg (principal_action_free N hN g x he)
    obtain ⟨A,B,hA,hB,hAB⟩ := t2_separation_nhds hneq
    have hpre : (fun z : ℍ => g • z) ⁻¹' A ∈ 𝓝 x :=
      (continuous_const_smul g).continuousAt.preimage_mem_nhds hA
    have hW : B ∩ (fun z : ℍ => g • z) ⁻¹' A ∈ 𝓝 x := Filter.inter_mem hB hpre
    obtain ⟨V,hVW,hVopen,hxV⟩ := mem_nhds_iff.mp hW
    refine ⟨V,hVopen,hxV,fun _ => ?_⟩
    apply Set.disjoint_left.mpr
    intro w hwimage hwV
    obtain ⟨z,hzV,rfl⟩ := hwimage
    exact Set.disjoint_left.mp hAB ((hVW hzV).2) ((hVW hwV).1)
  choose V hVopen hxV hVdis using hlocal
  let U : Set ℍ := V0 ∩ ⋂ g : bad, V g.val
  have hUopen : IsOpen U := hV0open.inter (isOpen_iInter_of_finite fun g : bad => hVopen g.val)
  have hxU : x ∈ U := ⟨hxV0,Set.mem_iInter.mpr fun g => hxV g.val⟩
  have hUK : U ⊆ K := fun z hz => hV0K hz.1
  have hUV (g : bad) : U ⊆ V g.val := fun z hz => Set.mem_iInter.mp hz.2 g
  refine ⟨U,hUopen,hxU,?_⟩
  intro g hg
  by_cases hgb : g ∈ bad
  · exact (hVdis g hg).mono (Set.image_mono (hUV ⟨g,hgb⟩)) (hUV ⟨g,hgb⟩)
  · apply Set.disjoint_left.mpr
    intro w hwimage hwU
    obtain ⟨z,hzU,rfl⟩ := hwimage
    apply hgb
    apply Set.nonempty_iff_ne_empty.mp
    exact ⟨g • z,⟨z,hUK hzU,rfl⟩,hUK hwU⟩

/-- The actual principal projection is injective on a genuine open neighborhood
of EVERY half-plane point. No injective-chart certificate is supplied. -/
theorem principalProjection_locally_injective (N : ℕ) (hN : 3 ≤ N) (x : ℍ) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧ Set.InjOn (principalProjection N) U := by
  classical
  obtain ⟨U,hU,hx,hdis⟩ := exists_disjoint_neighborhood N hN x
  refine ⟨U,hU,hx,?_⟩
  intro z hz w hw he
  have hrel := Quotient.exact he
  change ∃ g : CongruenceSubgroup.Gamma N, g • w = z at hrel
  obtain ⟨g,hg⟩ := hrel
  by_cases hg1 : g = 1
  · simpa only [hg1,one_smul] using hg.symm
  · exact False.elim (Set.disjoint_left.mp (hdis g hg1) ⟨w,hw,hg⟩ hz)

end
end InitialGap.PrincipalLocalCharts20261016
