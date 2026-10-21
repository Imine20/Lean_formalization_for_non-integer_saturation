import CarrierUnitMesh.UnitBallGrowth
import FractionalDimension.BalancedCarrierCover

/-! SOURCE-ONLY candidate. Positive constants are selected BEFORE every depth,
sheet type, actual encoding, point and natural radius. The original balanced
recipe and the SAME encoding are retained in J, K and Khat. No sphere/ball or
diameter premise, separate recipe choice, clique-metric replacement or family
nonemptiness certificate occurs. This is not a compiled theorem receipt. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 2200000
universe u

/-- Actual coarse and refined unit graphs have uniform power counts and linear
in-side diameters, including depth0 and radius0 via max(1,r). -/
theorem balanced_unit_graph_geometry {lo hi b : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha) (hb : 1≤b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(b:ℝ)) :
    ∃ cf Cf ck Ck : ℝ, 0<cf ∧ 0<Cf ∧ 0<ck ∧ 0<Ck ∧ ∀ m : ℕ,
      let S := balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
      ∀ {H : Type u} (e : H ≃ DigitWord b S.ratios.length),
        ((refinedUnitGraph S.ratios e).Connected ∧
          4*S.length≤(refinedUnitGraph S.ratios e).diam ∧
          (refinedUnitGraph S.ratios e).diam≤20*S.length+4) ∧
        ((coarseUnitGraph S.ratios e).Connected ∧
          2*S.length≤(coarseUnitGraph S.ratios e).diam ∧
          (coarseUnitGraph S.ratios e).diam≤20*S.length+4) ∧
        (∀ (v : RefinedVertex S.ratios e) (rad : ℕ),
          ((refinedBall S e v rad).card:ℝ)≤Cf*((max 1 rad:ℕ):ℝ)^(alpha+2) ∧
          (rad≤(refinedUnitGraph S.ratios e).diam →
            cf*((max 1 rad:ℕ):ℝ)^(alpha+2)≤((refinedBall S e v rad).card:ℝ))) ∧
        (∀ (v : CarrierVertex S.ratios e) (rad : ℕ),
          ((coarseBall S e v rad).card:ℝ)≤Ck*((max 1 rad:ℕ):ℝ)^(alpha+2) ∧
          (rad≤(coarseUnitGraph S.ratios e).diam →
            ck*((max 1 rad:ℕ):ℝ)^(alpha+2)≤((coarseBall S e v rad).card:ℝ))) := by
  obtain ⟨l,U,hl,hU,hcompare⟩ := balanced_fine_count_comparison
    (by omega : 0<lo) (by omega : 0<hi) horder ht0 ht1 ha b hgrowth
  have hhi : 1≤hi := by omega
  have hpos := unit_growth_constants_pos hi b alpha l U hhi hb hl
  refine ⟨fineGrowthLower hi alpha l,fineGrowthUpper hi b U,
    coarseGrowthLower hi b alpha l,coarseGrowthUpper hi b alpha U,
    hpos.1,hpos.2.1,hpos.2.2.1,hpos.2.2.2,?_⟩
  intro m S H e
  have hlen : S.ratios.length=m := by
    simp only [S,balancedSubdivision,balancedRatios,List.length_ofFn]
  have hupper (j : ℕ) (hj : j∈S.ratios) : j≤hi := by
    change j∈List.ofFn (fun i : Fin m => BalancedScales.factor lo hi theta i.val) at hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    unfold BalancedScales.factor
    split_ifs <;> omega
  have hscaleLower (k : ℕ) (hk : k≤S.ratios.length) :
      l*(suffixScale S.ratios k:ℝ)^alpha≤(b:ℝ)^(S.ratios.length-k) := by
    simpa only [S, balancedSubdivision, balancedRatios, List.length_ofFn] using (hcompare m k (by simpa only [hlen] using hk)).1
  have hscaleUpper (k : ℕ) (hk : k≤S.ratios.length) :
      (b:ℝ)^(S.ratios.length-k)≤U*(suffixScale S.ratios k:ℝ)^alpha := by
    simpa only [S, balancedSubdivision, balancedRatios, List.length_ofFn] using (hcompare m k (by simpa only [hlen] using hk)).2
  let g : H := encodedBaseSheet hb e
  have hf := fine_diameter_bounds S e g
  have hk := coarse_diameter_bounds S e g
  refine ⟨hf,hk,?_,?_⟩
  · intro v rad
    refine ⟨fineBall_power_upper S e hi hb hupper alpha U ha hU hscaleUpper v rad,?_⟩
    intro hrad
    exact fineBall_power_lower S e hi hhi hupper alpha l ha hl hscaleLower v rad (hrad.trans hf.2.2)
  · intro v rad
    refine ⟨coarseBall_power_upper S e hi hb hupper alpha U ha hU hscaleUpper v rad,?_⟩
    intro hrad
    exact coarseBall_power_lower S e hi hb hhi hupper alpha l ha hl hscaleLower v rad (hrad.trans hk.2.2)

end
end FractionalDimension.CarrierUnitMesh
