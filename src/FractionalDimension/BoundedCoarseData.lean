import FractionalDimension.SphereUpperBound

namespace FractionalDimension.CarrierGeometry

attribute [local instance] Classical.propDecidable

/-- Counting a grid window by its relative quotient, independently of the
root's location and the global side length. -/
theorem gridWindow_card_le (s q r M : ℕ) (hq : 0 < q) (hr : r ≤ M*q) :
    ((Finset.Icc (s-r) (s+r+1)).filter (fun t => q ∣ t)).card ≤ 2*M+3 := by
  classical
  let E := (Finset.Icc (s-r) (s+r+1)).filter (fun t => q ∣ t)
  let lo := s-r
  have props (t : E) : lo ≤ t.val ∧ t.val ≤ s+r+1 ∧ q ∣ t.val := by
    have ht := Finset.mem_filter.mp t.property
    have hb := Finset.mem_Icc.mp ht.1
    exact ⟨hb.1, hb.2, ht.2⟩
  have hindex (t : E) : t.val/q - lo/q < 2*M+3 := by
    obtain ⟨htlo, hthi, hdiv⟩ := props t
    have hmon : lo/q ≤ t.val/q := Nat.div_le_div_right htlo
    have hlow := Nat.div_mul_le_self lo q
    have hmod := Nat.mod_lt lo hq
    have heq := Nat.mod_add_div lo q
    have htq : t.val/q*q = t.val := Nat.div_mul_cancel hdiv
    have hdiff : t.val ≤ lo+2*r+1 := by dsimp [lo]; omega
    have hsub : t.val/q - lo/q + lo/q = t.val/q := Nat.sub_add_cancel hmon
    nlinarith
  let f : E → Fin (2*M+3) := fun t => ⟨t.val/q-lo/q, hindex t⟩
  have hinj : Function.Injective f := by
    intro t u he
    have he' : t.val/q-lo/q = u.val/q-lo/q := congrArg Fin.val he
    have ht := props t
    have hu := props u
    have hmt : lo/q ≤ t.val/q := Nat.div_le_div_right ht.1
    have hmu : lo/q ≤ u.val/q := Nat.div_le_div_right hu.1
    have hquot : t.val/q = u.val/q := by omega
    apply Subtype.ext
    have hteq := Nat.div_mul_cancel ht.2.2
    have hueq := Nat.div_mul_cancel hu.2.2
    nlinarith
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem coarseWallWindow_card_le (S : SubdivisionData) (s k r M : ℕ)
    (hr : r ≤ M * suffixScale S.ratios k) :
    (coarseWallWindow S.ratios s k r).card ≤ 2*M+3 :=
  gridWindow_card_le s _ r M (S.suffixScale_pos k) hr

/-- Uniform actual upper-sphere bound once the cutoff scale is comparable
to r. Every constant is independent of depth, radius, and root. -/
theorem sphere_card_upper_bounded_coarse {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (k r M : ℕ) (hb : 1 ≤ b)
    (hcut : 128 * suffixScale S.ratios k ≤ r)
    (hcompare : r ≤ M * suffixScale S.ratios k) :
    Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} ≤
      (b^(2*(2*M+3)) * (2^(2*M+3)*12) * (2^(2*M+3)*12) * 6) *
        r * b^(S.ratios.length-k) := by
  classical
  let E := coarseWallWindow S.ratios c.x.val k r
  let F := coarseWallWindow S.ratios c.y.val k r
  have hE : E.card ≤ 2*M+3 := coarseWallWindow_card_le S c.x.val k r M hcompare
  have hF : F.card ≤ 2*M+3 := coarseWallWindow_card_le S c.y.val k r M hcompare
  have hI : (coarseActiveIndices S.ratios k (E ∪ F)).card ≤ 2*(2*M+3) := by
    have h1 := coarseActiveIndices_card S.ratios k (E ∪ F)
    have h2 := Finset.card_union_le E F
    omega
  have hpI := pow_le_pow_right' hb hI
  have hpE := Nat.mul_le_mul_right 12 (pow_le_pow_right' (by omega : 1 ≤ 2) hE)
  have hpF := Nat.mul_le_mul_right 12 (pow_le_pow_right' (by omega : 1 ≤ 2) hF)
  have hbound := sphere_card_upper_windows S encode c k r hcut
  have hmul := Nat.mul_le_mul
    (Nat.mul_le_mul_right (b^(S.ratios.length-k)) hpI)
    (Nat.mul_le_mul_right (6*r) (Nat.mul_le_mul hpE hpF))
  have hh := hbound.trans hmul
  convert hh using 1
  ring

end FractionalDimension.CarrierGeometry
