import FractionalDimension.AmbientGapSpectralAvailability
import FractionalDimension.GammaPhysicalConstruction

/-! The actual original-Gamma construction from a genuine uniform ambient
Poincare positive gap. The existence of that gap remains explicit and unproved
here. No desired code, spectral certificate, distance or covering is an input. -/
namespace FractionalDimension.AmbientGapPhysicalConstruction
open GammaConstructionData ConcreteSeedAvailability CanonicalCongruenceQuotient
open CarrierGeometry CarrierRouter KPConstructionRows
open scoped Classical

/-- The sole analytic existence premise is the original ambient uniform positive
Poincare gap for one fixed inverse-closed integral alphabet. Every physical code
and ConstructionInputs field is derived on the original Gamma sheets.
The displayed ceiling sequence is a certified distance LOWER BOUND. -/
theorem exists_actual_construction_and_minimum {beta : ℝ} (hb : 2 < beta)
    {J : Type*} [Fintype J] [Nonempty J]
    (a0 : J → TowerSchreier.ZSL) (inv0 : J → J)
    (hi : Function.Involutive inv0) (ha : ∀ j, a0 (inv0 j) = (a0 j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun j => CongruenceTower.integerReduction u (a0 j)) g) :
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
  apply GammaPhysicalConstruction.exists_actual_construction_and_minimum hb (1/16)
    (by norm_num) (by norm_num)
  exact AmbientGapSpectralAvailability.cofinal_spectral_of_uniform_ambient
    a0 inv0 hi ha g hg ambient (1/16) (by norm_num)

end FractionalDimension.AmbientGapPhysicalConstruction