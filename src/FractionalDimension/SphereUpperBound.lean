import FractionalDimension.SphereEndpointWitnesses

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

attribute [local instance] Classical.propDecidable

noncomputable def coarseActiveIndices (js : List ℕ) (k : ℕ) (E : Finset ℕ) :
    Finset (Fin js.length) :=
  Finset.univ.filter (fun i => i.val < k ∧ ∃ t ∈ E, GateAt js i t)

theorem coarseActiveIndices_card (js : List ℕ) (k : ℕ) (E : Finset ℕ) :
    (coarseActiveIndices js k E).card ≤ E.card := by
  classical
  have ht (i : coarseActiveIndices js k E) : ∃ t, t ∈ E ∧ GateAt js i.val t :=
    (Finset.mem_filter.mp i.property).2.2
  let f : coarseActiveIndices js k E → E := fun i =>
    ⟨Classical.choose (ht i), (Classical.choose_spec (ht i)).1⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hgatei := (Classical.choose_spec (ht i)).2
    have hgatej := (Classical.choose_spec (ht j)).2
    have hv : Classical.choose (ht i) = Classical.choose (ht j) := congrArg Subtype.val he
    rw [hv] at hgatei
    exact Subtype.ext (gate_order_unique hgatei hgatej)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Coarse digits whose orders do not occur in the actual local windows
must equal the root digits. -/
theorem sphere_unlisted_coarse_eq {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k r : ℕ)
    (hr : (cellGraph S.ratios encode).dist c d = r) (i : Fin S.ratios.length)
    (hi : i.val < k)
    (hn : i ∉ coarseActiveIndices S.ratios k
      (coarseWallWindow S.ratios c.x.val k r ∪ coarseWallWindow S.ratios c.y.val k r)) :
    encode c.sheet i = encode d.sheet i := by
  classical
  by_contra hdiff
  obtain ⟨P, hP⟩ := (PairPlan.coarse_optimizer S encode c d k).1
  have hPr : P.length ≤ r := by
    have := (coarseDistance_correction S encode c d k).1
    omega
  have hmem : i ∈ coarseActiveIndices S.ratios k
      (coarseWallWindow S.ratios c.x.val k r ∪ coarseWallWindow S.ratios c.y.val k r) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hi, ?_⟩
    rcases P.covers i hi hdiff with ⟨t, ht, hg⟩ | ⟨t, ht, hg⟩
    · have hw : t ∈ coarseWallWindow S.ratios c.x.val k r :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          (P.X.walls_in_window ((Nat.le_max_left _ _).trans hPr) t ht), coarse_gate_grid hi hg⟩
      exact ⟨t, Finset.mem_union_left _ hw, hg⟩
    · have hw : t ∈ coarseWallWindow S.ratios c.y.val k r :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          (P.Y.walls_in_window ((Nat.le_max_right _ _).trans hPr) t ht), coarse_gate_grid hi hg⟩
      exact ⟨t, Finset.mem_union_right _ hw, hg⟩
  exact hn hmem

/-- Exact finite upper-sphere bound for the actual graph, obtained by the
proved affine counting theorem and actual coarse/fine digit encodings.
The remaining window factors are explicit, inspectable finite grid counts. -/
theorem sphere_card_upper_windows {H : Type*} [Fintype H] {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length) (k r : ℕ)
    (hcut : 128 * suffixScale S.ratios k ≤ r) :
    let E := coarseWallWindow S.ratios c.x.val k r
    let F := coarseWallWindow S.ratios c.y.val k r
    Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} ≤
      b^((coarseActiveIndices S.ratios k (E ∪ F)).card) *
      b^(S.ratios.length-k) *
      ((2^E.card * 12) * (2^F.card * 12) * (6*r)) := by
  classical
  dsimp only
  let E := coarseWallWindow S.ratios c.x.val k r
  let F := coarseWallWindow S.ratios c.y.val k r
  let I := coarseActiveIndices S.ratios k (E ∪ F)
  let X := Finset.Icc ((c.x.val:ℤ)-(r:ℤ)) ((c.x.val:ℤ)+(r:ℤ))
  let Y := Finset.Icc ((c.y.val:ℤ)-(r:ℤ)) ((c.y.val:ℤ)+(r:ℤ))
  let C := sphereAffineCandidates c.x.val c.y.val E F
  let cover := FractionalDimension.SphereCounting.affineCover X Y C (fun a => a) (r:ℤ)
  have hcoords (d : Cell H S.length) (hr : (cellGraph S.ratios encode).dist c d = r) :
      ((d.x.val:ℤ), (d.y.val:ℤ)) ∈ cover := by
    obtain ⟨a, ha, he⟩ := sphere_endpoint_affine_witness S encode c d k r hr hcut
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_filter.mpr ⟨?_, he⟩⟩
    exact sphere_endpoint_coordinate_window S encode c d r hr
  let f : {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} →
      (I → Fin b) × (fineIndices S.ratios k → Fin b) × cover := fun d =>
    (fun i => encode d.val.sheet i.val,
     fun i => encode d.val.sheet i.val,
     ⟨((d.val.x.val:ℤ), (d.val.y.val:ℤ)), hcoords d.val d.property⟩)
  have hinj : Function.Injective f := by
    intro d e he
    have hc : ((d.val.x.val:ℤ), (d.val.y.val:ℤ)) =
        ((e.val.x.val:ℤ), (e.val.y.val:ℤ)) := congrArg (fun z => z.2.2.val) he
    have hcoarse : (fun i : I => encode d.val.sheet i.val) =
        (fun i : I => encode e.val.sheet i.val) := congrArg Prod.fst he
    have hfine : (fun i : fineIndices S.ratios k => encode d.val.sheet i.val) =
        (fun i : fineIndices S.ratios k => encode e.val.sheet i.val) := congrArg (fun z => z.2.1) he
    apply Subtype.ext
    apply Cell.ext
    · apply encode.injective
      funext i
      by_cases hi : k ≤ i.val
      · exact congrFun hfine ⟨i, (mem_fineIndices _ _ _).mpr hi⟩
      · by_cases hI : i ∈ I
        · exact congrFun hcoarse ⟨i, hI⟩
        · have hd := sphere_unlisted_coarse_eq S encode c d.val k r d.property i (by omega) hI
          have he := sphere_unlisted_coarse_eq S encode c e.val k r e.property i (by omega) hI
          exact hd.symm.trans he
    · apply Fin.ext; have := congrArg Prod.fst hc; omega
    · apply Fin.ext; have := congrArg Prod.snd hc; omega
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    fineIndices_card] at hcard
  have hcover : cover.card ≤ (2^E.card * 12) * (2^F.card * 12) * (6*r) := by
    have hr1 : 1 ≤ r := by have := S.suffixScale_pos k; omega
    have h1 := FractionalDimension.SphereCounting.affine_cover_card_le X Y C (fun a => a) (r:ℤ)
      (fun a ha => sphereAffineCandidates_nonzero c.x.val c.y.val E F a ha)
    have h2 := sphereAffineCandidates_card c.x.val c.y.val E F
    have h3 := FractionalDimension.SphereCounting.centered_windows_card_sum_le c.x.val c.y.val r hr1
    exact h1.trans (Nat.mul_le_mul h2 h3)
  have hh := hcard.trans (Nat.mul_le_mul_left (b^I.card)
    (Nat.mul_le_mul_left (b^(S.ratios.length-k)) hcover))
  simpa only [Nat.mul_assoc] using hh

end FractionalDimension.CarrierGeometry
