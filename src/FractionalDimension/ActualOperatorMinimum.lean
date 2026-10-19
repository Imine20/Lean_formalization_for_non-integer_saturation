import FractionalDimension.OperatorMinimum
import FractionalDimension.AmbientGapActualParameters

/-! The literal all-operator intrinsic minimum on the SAME original Gamma
physical CSS family. The only remaining analytic existence input is a genuine
positive uniform ambient Poincare gap; no matrix/code identity is assumed. -/
namespace CSSHilbert.ActualOperatorMinimum
open FractionalDimension
open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open GammaConstructionData KPConstructionRows
open scoped Classical
noncomputable section
universe u

section ExactMatrices
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The actual QSite quotient and the actual deduplicated physical matrices,
using precisely the SAME fixed Fin reindexing as subdividedCode. -/
def actualMatrixFamily
    (S : ℕ → SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ) → I → IntegralSheet ell (S m))
    (b : (m : ℕ) → J → IntegralSheet ell (S m))
    (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j) = 0) : CSSMatrixFamily where
  n m := Fintype.card (QSite
    (TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB) (S m).length)
  xChecks m := Fintype.card (XSite
    (TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB) (S m).length)
  zChecks m := Fintype.card (ZSite
    (TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB) (S m).length)
  HX m := FiniteCSS.onFin (TannerSubdivision.physicalXMatrix
    (a m) (b m) invI invJ u v r z hA hB (S m).length)
  HZ m := FiniteCSS.onFin (TannerSubdivision.physicalZMatrix
    (a m) (b m) invI invJ u v r z hA hB (S m).length)
  orthogonal m := FiniteCSS.onFin_orthogonal _ _
    (TannerSubdivision.exact_physical_matrices_commute
      (a m) (b m) invI invJ u v r z hA hB (S m).length
      (SubdivisionStarGraph.length_mod_two (S m)))

/-- Definitional equality, including the exact physical qubit count and every
binary stabilizer subspace. No code is replaced or transported by assumption. -/
@[simp] theorem actualMatrixFamily_toStabilizerFamily
    (S : ℕ → SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ) → I → IntegralSheet ell (S m))
    (b : (m : ℕ) → J → IntegralSheet ell (S m))
    (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j) = 0) :
    (actualMatrixFamily S ell a b invI invJ u v r z hA hB).toStabilizerFamily =
      ConcreteFamily.actualFamily S ell a b invI invJ u v r z hA hB := rfl

/-- The physical length is exactly the original glued QSite cardinality. -/
@[simp] theorem actualMatrixFamily_n
    (S : ℕ → SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ) → I → IntegralSheet ell (S m))
    (b : (m : ℕ) → J → IntegralSheet ell (S m))
    (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j) = 0) (m : ℕ) :
    (actualMatrixFamily S ell a b invI invJ u v r z hA hB).n m =
      (ConcreteFamily.actualFamily S ell a b invI invJ u v r z hA hB).n m := rfl
end ExactMatrices

/-- One actual original-Gamma code family simultaneously has the true ordinary
mixed-Pauli distance/scales/saturation and the literal all-operator intrinsic
minimum beta, attained by an actual connected operator generating family.
No Pauli coordinates, span, local-degree or geometry assumptions restrict the
operator infimum. All coding/numerical inputs are derived from the genuine
uniform ambient gap; the existence of that gap itself remains explicit. -/
theorem exists_actual_operator_minimum_and_parameters {beta : ℝ} (hb : 2 < beta)
    {J : Type*} [Fintype J] [Nonempty J]
    (a0 : J → TowerSchreier.ZSL) (inv0 : J → J)
    (hi : Function.Involutive inv0) (ha : ∀ j, a0 (inv0 j) = (a0 j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ t, Schreier.Poincare
      (fun j => CongruenceTower.integerReduction t (a0 j)) g) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024*D) ≃ Fin (1024*D),
      let M := actualMatrixFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧
      ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) ∧
      ActualParameterScales.Consequences C beta construction.has_logical
        (fun m => ((R.S m).length : ℝ)) ∧
      minimumOperatorIntrinsicDimension.{u} M = (beta : EReal) ∧
      (∀ Q : OperatorPresentationFamily.{u} M,
        (beta : EReal) ≤ AssouadDim M.n Q.graphs) ∧
      ∃ Q : OperatorPresentationFamily.{u} M, AssouadDim M.n Q.graphs = (beta : EReal) := by
  obtain ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,hparams,_hmin,_P,_hP⟩ :=
    AmbientGapActualParameters.exists_actual_parameters_and_saturation hb a0 inv0 hi ha g hg ambient
  let M := actualMatrixFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
    W.rows.orthogonal_A W.rows.orthogonal_B
  have hconstruction : ConstructionInputs M.toStabilizerFamily beta := construction
  obtain ⟨hmin,Q,hQ⟩ := minimumOperatorIntrinsicDimension_eq_and_attained.{u} hconstruction
  exact ⟨R,D,W,a,b,invI,invJ,rfl,density,hdensity,construction,hformula,hparams,hmin,
    fun Q => all_operator_presentations_dimension_lower hconstruction Q,Q,hQ⟩
end
end CSSHilbert.ActualOperatorMinimum