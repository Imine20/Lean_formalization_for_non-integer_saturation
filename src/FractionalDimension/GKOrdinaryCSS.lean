import FractionalDimension.GKDualWeight
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]
variable (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)

theorem ordinary_pureX_centralizer (x : Pauli (Fintype.card (Face G I J)))
    (hx : x ∈ (code a b p q u v r z hA hB).centralizer) :
    (x.1,0) ∈ (code a b p q u v r z hA hB).centralizer := by
  intro s hs
  change s ∈ Submodule.span F2 (Set.range (generator a b p q u v r z)) at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨t,rfl⟩ := hs
    cases t with
    | inl t => simp [generator,symplectic]
    | inr t =>
      have hh := hx _ (Submodule.subset_span ⟨Sum.inr t,rfl⟩)
      simpa [generator,symplectic] using hh
  | zero => exact symplectic_zero_right _
  | add s t _ _ hs ht => rw [symplectic_add_right,hs,ht,zero_add]
  | smul c s _ hs => rw [symplectic_smul_right,hs,smul_zero]

theorem ordinary_pureZ_centralizer (x : Pauli (Fintype.card (Face G I J)))
    (hx : x ∈ (code a b p q u v r z hA hB).centralizer) :
    (0,x.2) ∈ (code a b p q u v r z hA hB).centralizer := by
  intro s hs
  change s ∈ Submodule.span F2 (Set.range (generator a b p q u v r z)) at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨t,rfl⟩ := hs
    cases t with
    | inl t =>
      have hh := hx _ (Submodule.subset_span ⟨Sum.inl t,rfl⟩)
      simpa [generator,symplectic] using hh
    | inr t => simp [generator,symplectic]
  | zero => exact symplectic_zero_right _
  | add s t _ _ hs ht => rw [symplectic_add_right,hs,ht,zero_add]
  | smul c s _ hs => rw [symplectic_smul_right,hs,smul_zero]

/-- CSSDistance's pure-component argument for the exact arbitrary supplied-row
seed. The row index types need not be finite. -/
theorem ordinary_logical_component (x : Pauli (Fintype.card (Face G I J)))
    (hx : (code a b p q u v r z hA hB).Logical x) :
    ((code a b p q u v r z hA hB).Logical (x.1,0) ∧ pauliWeight (x.1,0) ≤ pauliWeight x) ∨
    ((code a b p q u v r z hA hB).Logical (0,x.2) ∧ pauliWeight (0,x.2) ≤ pauliWeight x) := by
  have hcX := ordinary_pureX_centralizer a b p q u v r z hA hB x hx.1
  have hcZ := ordinary_pureZ_centralizer a b p q u v r z hA hB x hx.1
  by_cases hm : (x.1,0) ∈ (code a b p q u v r z hA hB).stabilizer
  · right
    refine ⟨⟨hcZ,?_⟩,CSSDistance.pureZ_weight_le x⟩
    intro hz
    have hh := (code a b p q u v r z hA hB).stabilizer.add_mem hm hz
    exact hx.2 (by simpa using hh)
  · exact Or.inl ⟨⟨hcX,hm⟩,CSSDistance.pureX_weight_le x⟩
end

section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]
theorem ordinary_faceVector_surjective (x : Fin (Fintype.card (Face G I J)) → F2) :
    ∃ w : Face G I J → F2, faceVector w = x := by
  refine ⟨fun f => x (Fintype.equivFin _ f),?_⟩
  funext k; simp [faceVector]
end

theorem ordinary_coefficient_pos (alpha rho : ℝ) (D : ℕ)
    (ha : 0 < alpha) (hr : 0 < rho) (hD : 0 < D) : 0 < alpha*rho^2/(4*D) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  positivity
end FractionalDimension.GKDistance
