import FractionalDimension.GKContradictionLogical
namespace FractionalDimension.GKDistance
open scoped BigOperators
section
variable {I J : Type*} [Fintype I] [Fintype J]
noncomputable def dualReindex (p : I ≃ I) : (I → F2) ≃ₗ[F2] (I → F2) where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := rfl
  map_smul' a x := rfl
noncomputable def dualCode (p : I ≃ I) (C : Submodule F2 (I → F2)) :=
  C.map (dualReindex p).toLinearMap
@[simp] theorem dualCode_mem (p : I ≃ I) (C : Submodule F2 (I → F2)) (x : I → F2) :
    x ∈ dualCode p C ↔ (fun i => x (p.symm i)) ∈ C := by
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa [dualReindex] using hy
  · intro h; exact ⟨fun i => x (p.symm i),h, by funext i; simp [dualReindex]⟩
theorem dualCode_dual (p : I ≃ I) (C : Submodule F2 (I → F2)) :
    binaryDual (dualCode p C) = dualCode p (binaryDual C) := by
  ext x
  rw [dualCode_mem]
  constructor
  · intro h y hy
    have hh := h (fun i => y (p i)) (by simpa using hy)
    change (∑ i, y (p i) * x i) = 0 at hh
    rw [← p.symm.sum_comp (fun i => y (p i) * x i)] at hh
    simpa using hh
  · intro h y hy
    have hh := h (fun i => y (p.symm i)) ((dualCode_mem p C y).mp hy)
    rw [← p.sum_comp (fun i => y (p.symm i) * x (p.symm i))] at hh
    simpa using hh

theorem dualCode_span {U : Type*} (p : I ≃ I) (u : U → I → F2) :
    Submodule.span F2 (Set.range (fun k i => u k (p i))) =
      dualCode p (Submodule.span F2 (Set.range u)) := by
  rw [dualCode, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨k,rfl⟩; exact ⟨u k,⟨k,rfl⟩,rfl⟩
  · rintro ⟨y,⟨k,rfl⟩,rfl⟩; exact ⟨k,rfl⟩

theorem dualWeight {K V : Type*} [Fintype K] [Zero V] (p : K ≃ K) (x : K → V) :
    weight (fun i => x (p i)) = weight x := by
  classical
  unfold weight
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact p.sum_comp (fun i => if x i ≠ 0 then 1 else 0)

theorem dualProduct (p : I ≃ I) (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (rho D : ℝ) (H : ProductExpansion CA CB rho D) :
    ProductExpansion (dualCode p CA) CB rho D := by
  intro z hz
  have hm : (fun i j => z (p.symm i) j) ∈ colSpace CA ⊔ rowSpace CB := by
    obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hz
    apply Submodule.mem_sup.mpr
    refine ⟨fun i j => c (p.symm i) j, ?_, fun i j => r (p.symm i) j, ?_, ?_⟩
    · intro j; exact (dualCode_mem p CA _).mp (hc j)
    · intro i; exact hr (p.symm i)
    · funext i j; exact congrFun (congrFun he (p.symm i)) j
  obtain ⟨c,hc,r,hr,he,hb⟩ := H _ hm
  refine ⟨fun i j => c (p i) j, ?_, fun i j => r (p i) j, ?_, ?_, ?_⟩
  · intro j; simpa using hc j
  · intro i; exact hr (p i)
  · funext i j
    simpa using congrFun (congrFun he (p i)) j
  · have hcols : nonzeroCols (fun i j => c (p i) j) = nonzeroCols c := by
      unfold nonzeroCols weight
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      have hh : (fun i => c (p i) j) = 0 ↔ (fun i => c i j) = 0 := by
        constructor
        · intro h; funext i; simpa using congrFun h (p.symm i)
        · intro h; funext i; exact congrFun h (p i)
      exact not_congr hh
    have hrows : nonzeroRows (fun i j => r (p i) j) = nonzeroRows r := dualWeight (V := J → F2) p r
    have hw : gridWeight (fun i j => z (p.symm i) j) = gridWeight z := by
      unfold gridWeight; apply Finset.sum_congr rfl; intro j _; exact dualWeight p.symm (fun i => z i j)
    simpa only [hcols,hrows,hw] using hb

theorem dualLocal (p : I ≃ I) (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (rho : ℝ) (D : ℕ) (H : LocalExpansionInputs CA CB rho D) :
    LocalExpansionInputs (dualCode p (binaryDual CA)) (binaryDual CB) rho D := by
  refine ⟨H.cardA,H.cardB,H.rho_pos,H.degree_pos,dualProduct p _ _ _ _ H.dual,?_⟩
  rw [dualCode_dual, binaryDual_involutive, binaryDual_involutive]
  exact dualProduct p _ _ _ _ H.primal
end
section
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]
theorem dualSpectral (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (D : ℕ) (la lb : ℝ) (C : CayleyExpansionInputs a b p q D la lb) :
    CayleyExpansionInputs (fun i => (a i)⁻¹) b p q D la lb := by
  refine ⟨C.cardA,C.cardB,?_,C.inverseB,C.involutionA,C.involutionB,?_,C.spectralB⟩
  · intro i; rw [C.inverseA]
  · have he : leftAdj (fun i => (a i)⁻¹) = leftAdj a := by
      funext f g
      change (∑ i, f ((a i)⁻¹ * g)) = ∑ i, f (a i * g)
      simp_rw [← C.inverseA]
      exact p.sum_comp (fun i => f (a i * g))
    rw [he]; exact C.spectralA
end
end FractionalDimension.GKDistance
