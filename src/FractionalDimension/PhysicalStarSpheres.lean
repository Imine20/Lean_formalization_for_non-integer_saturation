import FractionalDimension.ProjectionBlowupSpheres
import FractionalDimension.SubdivisionStarGraph
import FractionalDimension.PhysicalCliqueCover

/-!
Exact pointwise sphere transfer on the actual subdivided CSS star graph.
Its projection, nonempty fibers, upper fiber count and graph identity are
proved from the concrete construction, rather than assumed certificates.
-/

namespace FractionalDimension.TannerPhysicalPlacement
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport
open CliqueBlowupSpheres ProjectionBlowupSpheres
attribute [local instance] Classical.propDecidable
noncomputable section
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
  (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
  (invI : I≃I) (invJ : J≃J)
  (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
  (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C0" => TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
local notation "P0" => SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB
local notation "π0" => SubdivisionStarGraph.qubitLabelPlacement S ell a b invI invJ u v r z hA hB
local notation "G0" => cellGraph S.ratios (integralPrefixEncoding ell S.ratios.length)
local notation "ν0" => 8*Fintype.card I*Fintype.card J*Fintype.card U*
  Fintype.card V*Fintype.card R*Fintype.card ZLoc

theorem actual_star_projection_fiber_card_le
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (target : Cell (IntegralSheet ell S) S.length) :
    (Finset.univ.filter (fun q => π0 q=target)).card ≤ ν0 := by
  classical
  let e := Fintype.equivFin (QSite C0 S.length)
  have hc : (Finset.univ.filter (fun q => π0 q=target)).card =
      (finiteFiber (qubitPlacement S ell a b C0) target).card := by
    apply Finset.card_bij (fun q _ => e.symm q)
    · intro q hq
      exact (mem_finiteFiber _ _ _).mpr ((Finset.mem_filter.mp hq).2)
    · intro q _ q' _ heq
      exact e.symm.injective heq
    · intro q hq
      refine ⟨e q, ?_, e.symm_apply_apply q⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change qubitPlacement S ell a b C0 (e.symm (e q))=target
      rw [e.symm_apply_apply]
      exact (mem_finiteFiber _ _ _).mp hq
  rw [hc]
  exact exact_physical_fiber_card_le S ell a b invI invJ u v r z hA hB hu hv hr hz target

set_option maxHeartbeats 4000000 in
/-- All radii including one, on the original physical Fin-labelled graph.
Only the displayed base-sphere inequalities are transferred; all actual
projection, fiber and star-graph obligations are discharged internally. -/
theorem exact_star_sphere_power_bounds
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)
    (q : Fin (Fintype.card (QSite C0 S.length))) (rad : ℕ) (hrad : 1≤rad)
    (p lower upper : ℝ)
    (hlower : lower*(rad:ℝ)^p ≤ ((sphere G0 (π0 q) rad).card:ℝ))
    (hupper : ((sphere G0 (π0 q) rad).card:ℝ) ≤ upper*(rad:ℝ)^p) :
    lower*(rad:ℝ)^p ≤ ((sphere (P0).graph q rad).card:ℝ) ∧
      ((sphere (P0).graph q rad).card:ℝ) ≤ (ν0:ℝ)*(upper+1)*(rad:ℝ)^p := by
  have hπ : Function.Surjective π0 :=
    exact_physicalFinitePlacement_surjective S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0
  rw [SubdivisionStarGraph.starPresentation_graph S ell a b invI invJ u v r z hA hB hu hv hr hz]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (transfer_actual_sphere_power_bounds G0 π0 hπ
    (cellGraph_connected S (integralPrefixEncoding ell S.ratios.length)) q rad ν0 hrad
    (fun c => by
      convert actual_star_projection_fiber_card_le S ell a b invI invJ u v r z hA hB hu hv hr hz c using 1
      apply congrArg Finset.card
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl)
    p lower upper hlower hupper)

end
end FractionalDimension.TannerPhysicalPlacement
