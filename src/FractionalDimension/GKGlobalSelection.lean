import FractionalDimension.GKGlobalCorners
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed

/-- Actual stabilizer translation preserves nontriviality as well as the
centralizer, with no correctability assumption. -/
theorem global_logical_translate {n : ℕ} (S : BinaryStabilizer n) (p q : Pauli n)
    (hp : S.Logical p) (ht : q - p ∈ S.stabilizer) : S.Logical q := by
  constructor
  · change q ∈ S.centralizer
    have hh := S.centralizer.add_mem (S.stabilizer_le_centralizer ht) hp.1
    rw [sub_add_cancel] at hh
    exact hh
  · intro hq
    have hh := S.stabilizer.sub_mem hq ht
    apply hp.2
    convert hh using 1 <;> abel

section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- LZ Section 3 Lemma 7 for the frozen supplied-row code: a joint minimizer
exists in the actual logical coset; all four corner decompositions are
simultaneously minimal. Its norm is controlled by the original logical's
ordinary weight, rather than the weight of an unspecified coset representative.
No global norm lower bound is assumed or concluded. -/
theorem global_select_simultaneous_minimum
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (w : Face G I J → F2)
    (hw : (code a b invI invJ u v r z hA hB).Logical (faceVector w,0)) :
    ∃ d : GlobalData G I J,
      d.InCoset a b invI invJ CA CB (code a b invI invJ u v r z hA hB) w ∧
      (code a b invI invJ u v r z hA hB).Logical (faceVector (d.word a b invI invJ),0) ∧
      (∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB
        (code a b invI invJ u v r z hA hB) w → d.norm ≤ e.norm) ∧
      (∀ h, MinimalDecomposition CA CB (d.c00 h + d.r00 h) (d.c00 h) (d.r00 h)) ∧
      (∀ h, MinimalDecomposition CA CB (d.c11 h + d.r11 h) (d.c11 h) (d.r11 h)) ∧
      (∀ h, MinimalDecomposition CA CB (view10 a invI (d.word a b invI invJ) h)
        (view10 a invI (flatten11 a b invI invJ d.c11) h) (view10 a invI (flatten00 d.r00) h)) ∧
      (∀ h, MinimalDecomposition CA CB (view01 b invJ (d.word a b invI invJ) h)
        (view01 b invJ (flatten00 d.c00) h) (view01 b invJ (flatten11 a b invI invJ d.r11) h)) ∧
      rho * Delta / 2 * (d.norm : ℝ) ≤ (pauliWeight (faceVector w,0) : ℝ) := by
  classical
  obtain ⟨c10,r10,c01,r01,hm10,hm01,hweight⟩ :=
    pureX_logical_representation a b invI invJ u v r z hA hB CA CB hr hz rho Delta H w hw
  let d0 := assembleGlobal a b invI invJ c10 r10 c01 r01
  obtain ⟨hc,he⟩ := assembleGlobal_spec a b invI invJ CA CB w c10 r10 c01 r01
    (fun h => ⟨(hm10 h).1,(hm10 h).2.1,(hm10 h).2.2.1⟩)
    (fun h => ⟨(hm01 h).1,(hm01 h).2.1,(hm01 h).2.2.1⟩)
  have hi : d0.InCoset a b invI invJ CA CB (code a b invI invJ u v r z hA hB) w := by
    refine ⟨hc,?_⟩
    rw [he,sub_self]
    change (0 : Pauli _) ∈ _
    exact Submodule.zero_mem _
  obtain ⟨d,hd,hmin⟩ := global_exists_coset_minimum a b invI invJ CA CB _ w ⟨d0,hi⟩
  have hlogical : (code a b invI invJ u v r z hA hB).Logical
      (faceVector (d.word a b invI invJ),0) := by
    apply global_logical_translate _ _ _ hw
    convert hd.2 using 1
    apply Prod.ext
    · funext k
      rfl
    · exact sub_self _
  refine ⟨d,hd,hlogical,hmin,
    global_coset_minimal00 a b invI invJ u v r z hA hB CA CB hu hv w d hd hmin,
    global_coset_minimal11 a b invI invJ u v r z hA hB CA CB hu hv w d hd hmin,
    global_coset_minimal10 a b invI invJ CA CB _ w d hd hmin,
    global_coset_minimal01 a b invI invJ CA CB _ w d hd hmin,?_⟩
  have hn := hmin d0 hi
  have heq := global_assemble_norm a b invI invJ c10 r10 c01 r01
  change d0.norm = _ at heq
  rw [← heq] at hweight
  have hnR : (d.norm : ℝ) ≤ (d0.norm : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left hnR (div_nonneg (mul_nonneg H.rho_pos.le (Nat.cast_nonneg Delta)) (by norm_num))).trans hweight
end
end FractionalDimension.GKDistance
