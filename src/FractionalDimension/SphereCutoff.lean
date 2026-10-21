import FractionalDimension.BoundedCoarseData

namespace FractionalDimension.CarrierGeometry

/-- A proved global routing bound suffices to exclude the zero cutoff for
nonempty large spheres. No diameter estimate is assumed. -/
theorem actual_distance_le_five_side {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) :
    (cellGraph S.ratios encode).dist c d ≤ 5*S.length := by
  obtain ⟨p, hp⟩ := exists_same_prefix_walk S encode c d 0 (by intro i hi; omega)
  have hd := SimpleGraph.dist_le p
  have cx := c.x.isLt
  have cy := c.y.isLt
  have dx := d.x.isLt
  have dy := d.y.isLt
  simp only [suffixScale, List.drop_zero] at hp
  unfold coordinateGap at hp
  change p.length ≤ 3*S.length + _ + _ at hp
  omega

/-- The first suffix below r/128 exists and is comparable with r when all
subdivision ratios have a fixed upper bound. -/
theorem exists_comparable_cutoff (S : SubdivisionData) (J r : ℕ)
    (hJ : ∀ j ∈ S.ratios, j ≤ J) (hr : 128 ≤ r) (hside : r < 128*S.length) :
    ∃ k, 0 < k ∧ k ≤ S.ratios.length ∧
      128*suffixScale S.ratios k ≤ r ∧ r ≤ (128*J)*suffixScale S.ratios k := by
  have hex : ∃ k, 128*suffixScale S.ratios k ≤ r := by
    refine ⟨S.ratios.length, ?_⟩
    simpa [suffixScale] using hr
  let k := Nat.find hex
  have hk : 128*suffixScale S.ratios k ≤ r := Nat.find_spec hex
  have hklen : k ≤ S.ratios.length := Nat.find_min' hex (by simpa [suffixScale] using hr)
  have hkpos : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp only [he, suffixScale, List.drop_zero] at hk
    change 128*S.length ≤ r at hk
    omega
  have hprev : r < 128*suffixScale S.ratios (k-1) := by
    have hh := Nat.find_min hex (show k-1 < k by omega)
    omega
  let i : Fin S.ratios.length := ⟨k-1, by omega⟩
  have hi : i.val+1 = k := by dsimp [i]; omega
  have hfactor := suffixScale_factor S.ratios i
  have hratio : S.ratios[i.val] ≤ J := hJ _ (List.getElem_mem i.isLt)
  have hscale : suffixScale S.ratios (k-1) ≤ J*suffixScale S.ratios k := by
    rw [hi] at hfactor
    calc
      suffixScale S.ratios (k-1) = S.ratios[i.val] * suffixScale S.ratios k := hfactor
      _ ≤ J*suffixScale S.ratios k := Nat.mul_le_mul_right _ hratio
  exact ⟨k, hkpos, hklen, hk, by nlinarith⟩

/-- A large actual sphere endpoint supplies its own comparable cutoff. -/
theorem exists_cutoff_for_sphere {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (J r : ℕ)
    (hJ : ∀ j ∈ S.ratios, j ≤ J) (hr : 128 ≤ r)
    (hd : (cellGraph S.ratios encode).dist c d = r) :
    ∃ k, 0 < k ∧ k ≤ S.ratios.length ∧
      128*suffixScale S.ratios k ≤ r ∧ r ≤ (128*J)*suffixScale S.ratios k := by
  have hL := S.length_pos
  have hh := actual_distance_le_five_side S encode c d
  exact exists_comparable_cutoff S J r hJ hr (by omega)

/-- The actual balanced floor-increment construction has the fixed maximum
ratio max(lo,hi), independently of depth and interpolation slope. -/
theorem balancedRatios_le_max (lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    ∀ j ∈ balancedRatios lo hi theta m, j ≤ max lo hi := by
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  unfold BalancedScales.factor
  split_ifs
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

/-- Upper sphere count instantiated to the actual balanced construction,
with a comparable cutoff produced from an actual sphere endpoint. -/
theorem balanced_sphere_upper_cutoff {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta : ℝ) (m : ℕ) (hlo : 3 ≤ lo) (hhi : 3 ≤ hi)
    (hoddlo : Odd lo) (hoddhi : Odd hi) (hb : 1 ≤ b)
    (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (c d : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ) (hr : 128 ≤ r)
    (hd : (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r) :
    ∃ k, 0 < k ∧ k ≤ (balancedRatios lo hi theta m).length ∧
      128*suffixScale (balancedRatios lo hi theta m) k ≤ r ∧
      r ≤ (128*max lo hi)*suffixScale (balancedRatios lo hi theta m) k ∧
      Fintype.card {e : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist c e = r} ≤
      (b^(2*(2*(128*max lo hi)+3)) * (2^(2*(128*max lo hi)+3)*12) *
        (2^(2*(128*max lo hi)+3)*12) * 6) * r *
        b^((balancedRatios lo hi theta m).length-k) := by
  let S := balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi
  obtain ⟨k, hk0, hkm, hk, hcompare⟩ := exists_cutoff_for_sphere S encode c d (max lo hi) r
    (balancedRatios_le_max lo hi theta m) hr hd
  refine ⟨k, hk0, hkm, hk, hcompare, ?_⟩
  have hbound := sphere_card_upper_bounded_coarse S encode c k r (128*max lo hi) hb hk hcompare
  have hcard
      (inst : Fintype {e : Cell H S.length // (cellGraph S.ratios encode).dist c e = r}) :
      @Fintype.card {e : Cell H S.length // (cellGraph S.ratios encode).dist c e = r} inst =
        Fintype.card {e : Cell H (balancedRatios lo hi theta m).prod //
          (cellGraph (balancedRatios lo hi theta m) encode).dist c e = r} := by
    exact @Fintype.card_congr _ _ inst _ (Equiv.cast (by rfl))
  rw [hcard] at hbound
  simpa only [S, balancedSubdivision, SubdivisionData.length] using hbound

end FractionalDimension.CarrierGeometry
