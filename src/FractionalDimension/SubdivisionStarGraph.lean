import FractionalDimension.FiniteCSSStarGraph
import FractionalDimension.CarrierIncidentGraph
import FractionalDimension.PhysicalCornerChecks
import FractionalDimension.SubdivisionCode

namespace FractionalDimension.SubdivisionStarGraph
open CarrierGeometry CarrierRouter Subdivision TannerSubdivision TannerPhysicalPlacement LocalCodes

theorem length_mod_two (S : SubdivisionData) : S.length%2=1 := by
  obtain ⟨k,hk⟩ := S.length_odd
  omega

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
  (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
  (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)

local notation "C0" => exactSquares a b invI invJ u v r z hA hB

/-- Exactly the actual physical qubits, labelled by Fin as in the CSS code. -/
noncomputable def qubitLabelPlacement :
    Fin (Fintype.card (QSite C0 S.length)) → Cell (IntegralSheet ell S) S.length :=
  fun q => qubitPlacement S ell a b C0 ((Fintype.equivFin (QSite C0 S.length)).symm q)

/-- All actual original rows and nonzero same-center unordered pair XORs,
on the same actual subdivided stabilizer and physical qubits. -/
noncomputable def starPresentation :
    GeneratingPresentation (subdividedCode a b invI invJ u v r z hA hB S.length (length_mod_two S)) :=
  FiniteCSS.namedStarPresentation (HXsub C0 S.length) (HZsub C0 S.length)
    (exact_physical_matrices_commute a b invI invJ u v r z hA hB S.length (length_mod_two S))
    (physicalCheckCenter S ell a b C0)

/-- Exact actual star graph realization. All row-support and carrier-corner
conditions are discharged by the concrete placement and sorted pairing proofs. -/
theorem starPresentation_graph
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) :
    (starPresentation S ell a b invI invJ u v r z hA hB).graph =
      MetricTransport.cliqueBlowup
        (cellGraph S.ratios (integralPrefixEncoding ell S.ratios.length))
        (qubitLabelPlacement S ell a b invI invJ u v r z hA hB) := by
  have hentry (i : PhysicalCheck C0 S.length) (q : QSite C0 S.length) :
      FiniteCSS.namedEntry (HXsub C0 S.length) (HZsub C0 S.length) i q =
        physicalCheckEntry C0 S.length i q := by
    cases i <;> rfl
  unfold starPresentation qubitLabelPlacement
  rw [←intersectionGraph_cellIncident (integralPrefixEncoding ell S.ratios.length)]
  apply FiniteCSS.namedStarPresentation_graph _ _ _ _ _
    (CellIncident (integralPrefixEncoding ell S.ratios.length))
    (every_cell_incident (integralPrefixEncoding ell S.ratios.length))
  · intro i q hi
    rw [hentry] at hi
    exact exact_physicalCheck_support S ell a b invI invJ u v r z hA hB hu hv hr hz i q
      ((f2_ne_zero_iff_eq_one _).mp hi)
  · intro q vtx hi
    obtain ⟨i,he,hcenter⟩ :=
      exact_physical_corner_checks S ell a b invI invJ u v r z hA hB hu hv hr hz q vtx hi
    refine ⟨i,hcenter,?_⟩
    rw [hentry]
    rw [he]
    exact one_ne_zero

end FractionalDimension.SubdivisionStarGraph
