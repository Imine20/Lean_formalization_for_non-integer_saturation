import InitialGap.PrincipalChartMeasure

open UpperHalfPlane Topology
namespace InitialGap.PrincipalChartTransitions20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
noncomputable section

/-- Every actual chart transition agrees locally with ONE genuine principal
congruence action. The group element and open domain are derived, not supplied. -/
theorem principalChart_transition_locally_smul (N : ℕ) (hN : 3 ≤ N)
    (q r : PrincipalSurface N) (z : ℍ)
    (hz : z ∈ (principalChart N hN q).target)
    (hr : (principalChart N hN q).symm z ∈ (principalChart N hN r).source) :
    ∃ g : CongruenceSubgroup.Gamma N, ∃ U : Set ℍ,
      IsOpen U ∧ z ∈ U ∧ U ⊆ (principalChart N hN q).target ∧
      ∀ w ∈ U, principalChart N hN r ((principalChart N hN q).symm w) = g • w := by
  let A := principalChart N hN q
  let B := principalChart N hN r
  have hr' : principalProjection N z ∈ B.source := by
    simpa only [principalChart_inverse] using hr
  have hp : principalProjection N (B (principalProjection N z)) = principalProjection N z := by
    rw [← principalChart_inverse N hN r]
    exact B.left_inv hr'
  have hrel := Quotient.exact hp
  change ∃ g : CongruenceSubgroup.Gamma N, g • z = B (principalProjection N z) at hrel
  obtain ⟨g,hg⟩ := hrel
  let U : Set ℍ := A.target ∩ (fun w : ℍ => g • w) ⁻¹' B.target
  have hU : IsOpen U := A.open_target.inter
    (B.open_target.preimage (continuous_const_smul g))
  have hzU : z ∈ U := by
    refine ⟨hz,?_⟩
    change g • z ∈ B.target
    rw [hg]
    exact B.map_source hr'
  refine ⟨g,U,hU,hzU,fun _ h => h.1,?_⟩
  intro w hw
  simpa only [B,principalChart_inverse,principalProjection_smul] using B.right_inv hw.2

/-- The actual complex coordinate transition is locally the genuine integral
Mobius function, retaining the same Gamma(N) element and open domain. -/
theorem principalChart_transition_locally_mobius (N : ℕ) (hN : 3 ≤ N)
    (q r : PrincipalSurface N) (z : ℍ)
    (hz : z ∈ (principalChart N hN q).target)
    (hr : (principalChart N hN q).symm z ∈ (principalChart N hN r).source) :
    ∃ g : CongruenceSubgroup.Gamma N, ∃ U : Set ℍ,
      IsOpen U ∧ z ∈ U ∧ U ⊆ (principalChart N hN q).target ∧
      ∀ w ∈ U,
        ((principalChart N hN r ((principalChart N hN q).symm w) : ℍ) : ℂ) =
          complexMobius g.val (w : ℂ) := by
  obtain ⟨g,U,hU,hzU,hsub,he⟩ := principalChart_transition_locally_smul N hN q r z hz hr
  refine ⟨g,U,hU,hzU,hsub,?_⟩
  intro w hw
  rw [he w hw]
  exact (mobius_actual g.val w).symm

end
end InitialGap.PrincipalChartTransitions20261016
