import CarrierUnitMesh.UnitCovering
import FractionalDimension.IntegralCarrierCover

/-! SOURCE ONLY. Fixed-parameter specialization to the original nonabelian
Gamma quotient, with the exact existing integralPrefixEncoding. No numerical
recipe, CSS family, occurrence map, or spectral witness is selected anew. -/
namespace FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge
open CarrierGeometry
noncomputable section

def integralRefinedSize (ell : ℕ) (S : SubdivisionData) : ℕ :=
  refinedFiniteSize S (integralPrefixEncoding ell S.ratios.length)

def integralRefinedGraph (ell : ℕ) (S : SubdivisionData) :
    SimpleGraph (Fin (integralRefinedSize ell S)) :=
  refinedFiniteGraph S (integralPrefixEncoding ell S.ratios.length)

def integralCoarseSize (ell : ℕ) (S : SubdivisionData) : ℕ :=
  coarseFiniteSize S (integralPrefixEncoding ell S.ratios.length)

def integralCoarseGraph (ell : ℕ) (S : SubdivisionData) :
    SimpleGraph (Fin (integralCoarseSize ell S)) :=
  coarseFiniteGraph S (integralPrefixEncoding ell S.ratios.length)

/-- Fixed before all depths and radii, with branching positivity derived from
3^(3ell). This also includes ell=0 and depth0; no nonempty input is required. -/
theorem integral_balanced_unit_uniformCover (ell : ℕ) {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (CongruenceDigits.branching ell:ℝ)) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
    UniformCover (fun m => integralRefinedSize ell (S m))
      (fun m => integralRefinedGraph ell (S m)) (alpha+2) ∧
    UniformCover (fun m => integralCoarseSize ell (S m))
      (fun m => integralCoarseGraph ell (S m)) (alpha+2) := by
  have hb : 1 ≤ CongruenceDigits.branching ell := by
    unfold CongruenceDigits.branching
    exact one_le_pow₀ (by decide : 1 ≤ (3:ℕ))
  exact balanced_unit_uniformCover hlo horder hlodd hhodd ht0 ht1 ha hb hgrowth
    (fun m => integralPrefixEncoding ell (balancedRatios lo hi theta m).length)

/-- The all-real upper Assouad bounds are consequences on those SAME two graphs. -/
theorem integral_balanced_unit_assouad_le (ell : ℕ) {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (CongruenceDigits.branching ell:ℝ)) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
    AssouadDim (fun m => integralRefinedSize ell (S m))
      (fun m => integralRefinedGraph ell (S m)) ≤ ((alpha+2:ℝ):EReal) ∧
    AssouadDim (fun m => integralCoarseSize ell (S m))
      (fun m => integralCoarseGraph ell (S m)) ≤ ((alpha+2:ℝ):EReal) := by
  obtain ⟨hf,hc⟩ := integral_balanced_unit_uniformCover ell hlo horder hlodd hhodd ht0 ht1 ha hgrowth
  exact ⟨AssouadDim_le_of_cover hf, AssouadDim_le_of_cover hc⟩

end
end FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge
