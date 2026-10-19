import FractionalDimension.ActualParameterScales
import FractionalDimension.AmbientGapPhysicalConstruction

/-! Genuine actual parameter and saturation theorem on the same original Gamma
family. Uniform ambient positive Poincare remains the explicit analytic premise. -/
namespace FractionalDimension.AmbientGapActualParameters
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open ActualParameterScales Filter
open scoped Classical

/-- One actual original-Gamma family simultaneously realizes the attained intrinsic
minimum, genuine mixed-Pauli ordinary distances, all-index n/k/d scale bounds,
Mathlib Theta and saturation. The ceiling is only the separate certified lower
sequence in ConstructionInputs. No desired scale, logical existence, distance,
covering, LLWH or spectral-output certificate is a final hypothesis. -/
theorem exists_actual_parameters_and_saturation {beta : ℝ} (hb : 2 < beta)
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
      Consequences C beta construction.has_logical (fun m => ((R.S m).length : ℝ)) ∧
      minimumIntrinsicDimension C = (beta : EReal) ∧
      ∃ P : PresentationFamily C, AssouadDim C.n (presentationGraphs P) = (beta : EReal) := by
  obtain ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,hmin,P,hP⟩ :=
    AmbientGapPhysicalConstruction.exists_actual_construction_and_minimum hb a0 inv0 hi ha g hg ambient
  have hbounds := actual_six_bounds hb R D W a b invI invJ density hdensity construction hformula
  have hL (m : ℕ) : (0 : ℝ) < (R.S m).length := by exact_mod_cast (R.S m).length_pos
  have ht : Tendsto (fun m => ((R.S m).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp R.length_tendsto
  exact ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,
    consequences_of_six_bounds _ beta construction.has_logical _ hb hL ht hbounds,hmin,P,hP⟩

end FractionalDimension.AmbientGapActualParameters