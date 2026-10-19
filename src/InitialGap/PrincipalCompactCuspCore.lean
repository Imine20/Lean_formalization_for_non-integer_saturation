import InitialGap.IntegralOrbitHeight
import InitialGap.PrincipalLocalHomeomorphism
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Algebra.Support

/-! Actual compact lifts and a common cusp endpoint for every integral sheet.
No smoothness, freeness, or compactness of the quotient is assumed. -/
namespace InitialGap.PrincipalCompactCuspCore20261016
open UpperHalfPlane Topology
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
noncomputable section

/-- An open surjection from a weakly locally compact space lifts compact sets
into actual compact sets. The compact lift is constructed, not supplied. -/
theorem compact_lift_of_open_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [WeaklyLocallyCompactSpace X]
    (p : X → Y) (hp : IsOpenMap p) (hsurj : Function.Surjective p)
    (K : Set Y) (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ p '' L := by
  classical
  choose x hx using hsurj
  choose C hC hCx using fun q : Y => exists_compact_mem_nhds (x q)
  let U : Y → Set Y := fun q => p '' interior (C q)
  have hU : ∀ q, IsOpen (U q) := fun q => hp _ isOpen_interior
  have hqU : ∀ q, q ∈ U q := fun q =>
    ⟨x q, mem_interior_iff_mem_nhds.mpr (hCx q), hx q⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU
    (fun q _ => Set.mem_iUnion.mpr ⟨q,hqU q⟩)
  refine ⟨⋃ q ∈ s, C q, s.isCompact_biUnion (fun q _ => hC q), ?_⟩
  intro q hq
  obtain ⟨i,hi,hqi⟩ := Set.mem_iUnion₂.mp (hs hq)
  obtain ⟨z,hz,hzq⟩ := hqi
  exact ⟨z,Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hz⟩,hzq⟩

/-- The original principal orbit projection admits compact lifts at EVERY level. -/
theorem principal_compact_lift (N : ℕ) (K : Set (PrincipalSurface N))
    (hK : IsCompact K) : ∃ L : Set ℍ, IsCompact L ∧ K ⊆ principalProjection N '' L :=
  compact_lift_of_open_surjective (principalProjection N)
    (principalProjection_openQuotient N).isOpenMap
    (principalProjection_openQuotient N).surjective K hK

/-- A compactly supported actual quotient function vanishes above ONE height
on ALL integral sheets, including every actual congruence-coset representative. -/
theorem compact_support_all_sheets_vanish (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : IntegralGroup) (z : ℍ),
      B < z.im → f (bundleMap N g z) = 0 := by
  obtain ⟨L,hL,hcover⟩ := principal_compact_lift N (tsupport f) hf
  obtain ⟨B,hB,hbound⟩ :=
    IntegralOrbitHeight20261016.compact_integral_orbit_height_bounded L hL
  refine ⟨B,hB,?_⟩
  intro g z hz
  by_contra hnonzero
  have hq : bundleMap N g z ∈ tsupport f :=
    subset_closure (show bundleMap N g z ∈ Function.support f from hnonzero)
  obtain ⟨w,hw,hweq⟩ := hcover hq
  have hrel := Quotient.exact hweq.symm
  change ∃ h : CongruenceSubgroup.Gamma N, h • w = g⁻¹ • z at hrel
  obtain ⟨h,hh⟩ := hrel
  have hzrep : (g * h.val) • w = z := by
    rw [mul_smul]
    change g • (h • w) = z
    rw [hh,smul_inv_smul]
  have hle := hbound (g * h.val) w hw
  rw [hzrep] at hle
  exact (not_lt_of_ge hle) hz

/-- Raising the support bound strictly gives a genuine Hardy endpoint at B,
not merely vanishing at heights greater than B. -/
theorem compact_support_common_endpoint (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : HasCompactSupport f) (Y : ℝ) :
    ∃ B : ℝ, 0 < B ∧ 2 * Y < B ∧
      ∀ (g : IntegralGroup) (z : ℍ), B ≤ z.im → f (bundleMap N g z) = 0 := by
  obtain ⟨S,hS,hvanish⟩ := compact_support_all_sheets_vanish N f hf
  refine ⟨max (2 * Y) S + 1, ?_, ?_, ?_⟩
  · have := le_max_right (2 * Y) S
    linarith
  · have := le_max_left (2 * Y) S
    linarith
  · intro g z hz
    apply hvanish g z
    have := le_max_right (2 * Y) S
    linarith

end
end InitialGap.PrincipalCompactCuspCore20261016
