import FractionalDimension.ConductorWeightTransport

namespace FractionalDimension.ConductorCharacters
open ConductorRestriction
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem lift_orbit_element (l u : ℕ) (g : PrimePowerSL2Count.H u) :
    ∃ t : G (l+(u+1)), reduction (by omega : u+1 ≤ l+(u+1)) t = g.val := by
  obtain ⟨t,ht⟩ := TowerLift.lift_to_higher (by omega : u ≤ l+u) g
  exact ⟨t.val, ht⟩

/-- Every actual primitive weight has at least its genuine conjugacy-orbit dimension. -/
theorem orbit_le_finrank [Module.Finite ℂ V] (l u : ℕ) (hkl : u+1 ≤ l)
    (ρ : Representation ℂ (G (l+(u+1))) V) (A : C (u+1)) (v : V) (hv : v ≠ 0)
    (hweight : ∀ X, kernelRepresentation l (u+1) hkl ρ (Multiplicative.ofAdd X) v =
      character (u+1) A X • v) :
    Nat.card (PrimitiveOrbit.Orbit u (matrixOf (u+1) A)) ≤ Module.finrank ℂ V := by
  classical
  let O := PrimitiveOrbit.Orbit u (matrixOf (u+1) A)
  letI : Fintype O := Fintype.ofFinite _
  have hLift (B : O) : ∃ t : G (l+(u+1)),
      matrixOf (u+1) (conjugate (u+1) (reduction (by omega : u+1 ≤ l+(u+1)) t) A) = B.val := by
    obtain ⟨g,hg⟩ := B.property
    obtain ⟨t,ht⟩ := lift_orbit_element l u g
    refine ⟨t, ?_⟩
    rw [matrixOf_conjugate, ht]
    exact hg
  choose t ht using hLift
  let weights : O → C (u+1) := fun B =>
    conjugate (u+1) (reduction (by omega : u+1 ≤ l+(u+1)) (t B)) A
  have hinj : Function.Injective weights := by
    intro B D h
    apply Subtype.ext
    rw [← ht B, ← ht D]
    exact congrArg (matrixOf (u+1)) h
  have hdim := weights_card_le_finrank (u+1) (kernelRepresentation l (u+1) hkl ρ)
    weights hinj (fun B => ρ (t B) v)
    (fun B => representation_nonzero _ ρ (t B) hv)
    (fun B => transport_weight l (u+1) hkl ρ (t B) A v hweight)
  simpa only [← Nat.card_eq_fintype_card] using hdim

/-- The dimension bound, obtained from actual last-kernel nontriviality and Fourier projectors. -/
theorem primitive_conductor_dimension [Module.Finite ℂ V]
    (n : ℕ) (hn : 2 ≤ n) (ρ : Representation ℂ (G n) V)
    (hρ : NewConductor n ρ) : 3^n ≤ 324 * Module.finrank ℂ V := by
  generalize hu : n/2-1 = u
  generalize hl : n-n/2 = l
  have he : l+(u+1) = n := by omega
  have hkl : u+1 ≤ l := by omega
  subst n
  obtain ⟨A,hA,v,hv⟩ := newConductor_primitive_weight l u hkl ρ hρ
  have hd := orbit_le_finrank l u hkl ρ A
    (projector (u+1) (kernelRepresentation l (u+1) hkl ρ) A v) hv
    (fun X => action_projector (u+1) (kernelRepresentation l (u+1) hkl ρ) A X v)
  have ho := PrimitiveOrbit.orbit_conductor_scale (l+(u+1)) hn
  rw [hu] at ho
  exact (ho A.1 A.2.1 A.2.2 hA).trans (Nat.mul_le_mul_left 324 hd)

/-- The requested universal constant, with no weight or dimension certificate as a premise. -/
theorem primitive_conductor_dimension_1000 [Module.Finite ℂ V]
    (n : ℕ) (hn : 2 ≤ n) (ρ : Representation ℂ (G n) V)
    (hρ : NewConductor n ρ) : 3^n ≤ 1000 * Module.finrank ℂ V := by
  have h := primitive_conductor_dimension n hn ρ hρ
  omega

end FractionalDimension.ConductorCharacters
