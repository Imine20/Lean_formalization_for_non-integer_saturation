import FractionalDimension.PhysicalCliqueCover
import FractionalDimension.SubdivisionStarGraph
import FractionalDimension.PresentationBounds

/-!
# Uniform all-scale cover of the actual original star presentation family

Both finite relabelings use actual equivalences. Actual original QSite fibers
are proved nonempty and uniformly bounded. The final balanced theorem proves
the carrier cover internally and retains every original physical stabilizer.
-/



namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

section Family
variable (S : ℕ→SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ)→I→IntegralSheet ell (S m)) (b : (m : ℕ)→J→IntegralSheet ell (S m))
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C" => (fun m => TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB)
local notation "N" => (fun m => physicalFiniteSize (S m) ell (C m))
local notation "P" => (fun m => SubdivisionStarGraph.starPresentation (S m) ell (a m) (b m) invI invJ u v r z hA hB)
local notation "Base" => (fun m => carrierFiniteGraph (S m) (integralPrefixEncoding ell (List.length (SubdivisionData.ratios (S m)))))

/-- Transport of the already proved base cover to the actual original star
presentation, discharging its projection, fibers, and graph identity internally. -/
theorem star_family_uniformCover_of_carrierCover {s : ℝ} (hs : 0≤s)
    (hcover : UniformCover (fun m => carrierFiniteSize (IntegralSheet ell (S m)) (S m)) Base s)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) : UniformCover N (fun m => (P m).graph) s := by
  classical
  let π := fun m (q : Fin (N m)) =>
    carrierFiniteIso (S m) (integralPrefixEncoding ell (S m).ratios.length)
      (SubdivisionStarGraph.qubitLabelPlacement (S m) ell (a m) (b m) invI invJ u v r z hA hB q)
  have hπ : ∀ m, Function.Surjective (π m) := by
    intro m
    apply Function.Surjective.comp (carrierFiniteIso (S m)
      (integralPrefixEncoding ell (S m).ratios.length)).surjective
    exact exact_physicalFinitePlacement_surjective (S m) ell (a m) (b m) invI invJ
      u v r z hA hB hu hv hr hz i0 j0
  let ν := 8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc
  have hν : ∀ m target, (Finset.univ.filter (fun q => π m q=target)).card≤ν := by
    intro m target
    have hcard := finiteFiber_reindex_card
      (Fintype.equivFin (QSite (C m) (S m).length))
      (carrierFiniteIso (S m) (integralPrefixEncoding ell (S m).ratios.length)).toEquiv
      (qubitPlacement (S m) ell (a m) (b m) (C m)) target
    change (Finset.univ.filter (fun q =>
      (carrierFiniteIso (S m) (integralPrefixEncoding ell (S m).ratios.length)).toEquiv
        (qubitPlacement (S m) ell (a m) (b m) (C m)
          ((Fintype.equivFin (QSite (C m) (S m).length)).symm q))=target)).card≤ν
    rw [hcard]
    exact exact_physical_fiber_card_le (S m) ell (a m) (b m) invI invJ u v r z hA hB hu hv hr hz _
  have hresult := uniformCover_cliqueBlowup hs hcover π hπ ν hν
  have hgraphs : (fun m => (P m).graph)=(fun m => cliqueBlowup (Base m) (π m)) := by
    funext m
    rw [SubdivisionStarGraph.starPresentation_graph (S m) ell (a m) (b m) invI invJ
      u v r z hA hB hu hv hr hz]
    exact cliqueBlowup_base_iso_eq (carrierFiniteIso (S m)
      (integralPrefixEncoding ell (S m).ratios.length))
      (SubdivisionStarGraph.qubitLabelPlacement (S m) ell (a m) (b m) invI invJ u v r z hA hB)
  rw [hgraphs]
  exact hresult

/-- The actual balanced original star family has cover exponent alpha+2.
The recipe equality is definitional for the printed chosen subdivision family;
it prevents dependent type elaboration from expanding the whole CSS datatype.
No covering, graph, corner, projection, or fiber condition is assumed. -/
theorem balanced_star_family_uniformCover
    {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (hrecipe : S=fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) : UniformCover N (fun m => (P m).graph) (alpha+2) := by
  have hbase : UniformCover (fun m => carrierFiniteSize (IntegralSheet ell (S m)) (S m)) Base (alpha+2) := by
    cases hrecipe
    have hb : 1≤CongruenceDigits.branching ell := one_le_pow₀ (by decide : 1≤(3:ℕ))
    exact balanced_carrier_uniformCover
      (H := fun m => IntegralSheet ell (balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd))
      hlo horder hlodd hhodd ht0 ht1 ha hb hgrowth
      (fun m => integralPrefixEncoding ell (balancedRatios lo hi theta m).length)
  exact star_family_uniformCover_of_carrierCover S ell a b invI invJ u v r z hA hB
    (by linarith : 0≤alpha+2) hbase hu hv hr hz i0 j0

/-- Actual connectedness follows from the completed all-scale graph cover. -/
theorem balanced_star_family_connected
    {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (hrecipe : S=fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) : ConnectedFamily N (fun m => (P m).graph) :=
  (balanced_star_family_uniformCover S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0).1

/-- All actual original and same-center pair-XOR listed generator weights
are uniformly bounded as a consequence of their actual presentation graph. -/
theorem balanced_star_family_generator_weights
    {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (hrecipe : S=fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) :
    ∃ D : ℝ, 0<D ∧ ∀ m (j : Fin (P m).generatorCount),
      (pauliWeight ((P m).generator j):ℝ)≤D :=
  (balanced_star_family_uniformCover S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0).generator_weight_bound

end Family
end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.star_family_uniformCover_of_carrierCover
#print axioms FractionalDimension.TannerPhysicalPlacement.balanced_star_family_uniformCover
#print axioms FractionalDimension.TannerPhysicalPlacement.balanced_star_family_connected
#print axioms FractionalDimension.TannerPhysicalPlacement.balanced_star_family_generator_weights