import FractionalDimension.GKLocal
namespace FractionalDimension.GKDistance
open scoped BigOperators
section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem gridWeight_transpose (x : I → J → F2) :
    gridWeight (fun j i => x i j) = gridWeight x := by
  classical
  unfold gridWeight weight
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- GK Lemma 9, the other factor. -/
theorem factorB_distance {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} {rho Delta : ℝ}
    (h : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (i : I) (v : J → F2) (hv : v ∈ CB) (hne : v ≠ 0) :
    rho * Delta ≤ weight v := by
  classical
  let z : I → J → F2 := fun k j => if k = i then v j else 0
  have hm : z ∈ rowSpace (I := I) CB := by
    change ∀ k, z k ∈ CB
    intro k
    by_cases hk : k = i
    · simpa [z, hk] using hv
    · simp only [z, hk, ite_false]
      exact CB.zero_mem
  have hn : z ≠ 0 := by
    intro he
    apply hne
    funext j
    simpa [z] using congrFun (congrFun he i) j
  have hw : gridWeight z = weight v := by
    rw [← gridWeight_transpose]
    exact gridWeight_singleCol i v
  rw [← hw]
  exact sumCode_distance h hpos z (Submodule.mem_sup_right hm) hn

/-- Minimality is about number of nonzero local lines, not Hamming weight. -/
def MinimalDecomposition (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (z c r : I → J → F2) : Prop :=
  c ∈ colSpace CA ∧ r ∈ rowSpace CB ∧ z = c + r ∧
  ∀ c' ∈ colSpace CA, ∀ r' ∈ rowSpace CB, z = c' + r' →
    nonzeroCols c + nonzeroRows r ≤ nonzeroCols c' + nonzeroRows r'

/-- Well-founded minimization supplies the local minimal representation used by LZ. -/
theorem exists_minimal_decomposition (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (z : I → J → F2)
    (hz : z ∈ colSpace CA ⊔ rowSpace CB) :
    ∃ c r, MinimalDecomposition CA CB z c r := by
  classical
  let P : ℕ → Prop := fun n => ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB,
    z = c + r ∧ nonzeroCols c + nonzeroRows r = n
  have hex : ∃ n, P n := by
    obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hz
    exact ⟨_, c,hc,r,hr,he.symm,rfl⟩
  obtain ⟨c,hc,r,hr,he,hn⟩ := Nat.find_spec hex
  refine ⟨c,r,hc,hr,he,?_⟩
  intro c' hc' r' hr' he'
  rw [hn]
  exact Nat.find_min' hex ⟨c',hc',r',hr',he',rfl⟩

/-- Product expansion applies to every minimum-line representation; no robustness
premise is imposed on an arbitrarily selected decomposition. -/
theorem minimal_decomposition_robust {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} {rho Delta : ℝ}
    (h : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (z c r : I → J → F2) (hm : MinimalDecomposition CA CB z c r) :
    rho * Delta * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight z := by
  have hz : z ∈ colSpace CA ⊔ rowSpace CB :=
    Submodule.mem_sup.mpr ⟨c,hm.1,r,hm.2.1,hm.2.2.1.symm⟩
  obtain ⟨c',hc',r',hr',he',hw⟩ := h z hz
  have hmin : ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤
      (nonzeroCols c' + nonzeroRows r' : ℕ) := by
    exact_mod_cast hm.2.2.2 c' hc' r' hr' he'
  exact (mul_le_mul_of_nonneg_left hmin hpos).trans hw

/-- Two decompositions differ by one common element of the intersection.
The identification with CA tensor CB is proved downstream in GKTensor. -/
theorem decomposition_transfer {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} (c r c' r' : I → J → F2)
    (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (hc' : c' ∈ colSpace CA) (hr' : r' ∈ rowSpace CB)
    (he : c + r = c' + r') :
    ∃ t ∈ colSpace CA ⊓ rowSpace CB, c' = c + t ∧ r' = r - t := by
  refine ⟨c' - c, ⟨(colSpace CA).sub_mem hc' hc, ?_⟩, ?_, ?_⟩
  · have ht : c' - c = r - r' := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm] using he.symm
    rw [ht]
    exact (rowSpace CB).sub_mem hr hr'
  · abel
  · have ht : c' - c = r - r' := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm] using he.symm
    rw [ht]
    abel
end
end FractionalDimension.GKDistance
