import FractionalDimension.GammaConstructionInputs
import FractionalDimension.CompletedExternalInputs

/-! The actual original-Gamma physical construction and intrinsic minimum,
conditional only on explicitly genuine cofinal uniform spectral availability. -/
namespace FractionalDimension.GammaPhysicalConstruction
open GammaConstructionData GammaConstructionInputs ConcreteSeedAvailability
open CarrierGeometry CarrierRouter CanonicalCongruenceQuotient KPConstructionRows
open scoped Classical
set_option maxHeartbeats 1600000

/-- Original-Gamma spectral availability is the only outstanding mathematical
existence premise. Every local code, physical code, distance, covering and
ConstructionInputs field is constructed by the proof, on the original sheets. -/
theorem exists_actual_construction_and_minimum {beta : ℝ} (hb : 2 < beta)
    (epsilon : ℝ) (he : 0 ≤ epsilon) (heSmall : epsilon < 1/8)
    (havailable : ∀ N : ℕ, ∃ D : ℕ, N ≤ D ∧
      SpectralFamilyAvailability (fun t => GammaQuotient t) epsilon D) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024*D)≃Fin (1024*D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B
      ∃ density : ℝ, 0 < density ∧
      ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) ∧
      minimumIntrinsicDimension C = (beta : EReal) ∧
      ∃ P : PresentationFamily C, AssouadDim C.n (presentationGraphs P) = (beta : EReal) := by
  obtain ⟨D,W,a0,b0,invI,invJ,c,_,hc,hseed0⟩ :=
    exists_fixed_seed_of_spectral_availability (fun t => GammaQuotient t)
      epsilon he heSmall havailable 1
  obtain ⟨R⟩ := recipe_nonempty hb
  let a : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m) :=
    fun m => a0 (R.ell*(R.S m).ratios.length)
  let b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m) :=
    fun m => b0 (R.ell*(R.S m).ratios.length)
  have hseed (m : ℕ) : (TannerSeed.code (a m) (b m) invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B).DistanceAtLeast
        ⌈c*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)⌉₊ :=
    (hseed0 (R.ell*(R.S m).ratios.length)).2.2
  obtain ⟨construction,hformula⟩ := assemble hb R D W a b invI invJ c hc hseed
  obtain ⟨hmin,hattain⟩ := minimumIntrinsicDimension_eq_and_attained_without_external_inputs construction
  have hconstant : (0 : ℝ) < KPLocalRows.subdivisionDistanceConstant (1024*D) := by
    exact_mod_cast (show 0 < KPLocalRows.subdivisionDistanceConstant (1024*D) from by
      unfold KPLocalRows.subdivisionDistanceConstant Subdivision.coneControl; omega)
  exact ⟨R,D,W,a,b,invI,invJ,c/(KPLocalRows.subdivisionDistanceConstant (1024*D) : ℝ),
    div_pos hc hconstant,construction,hformula,hmin,hattain⟩

end FractionalDimension.GammaPhysicalConstruction
