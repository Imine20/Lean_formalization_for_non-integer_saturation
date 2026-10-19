import FractionalDimension.PhysicalCornerChecks
import FractionalDimension.CliqueBlowup

/-!
# Exact finite relabeling of the actual physical carrier clique graph

Physical vertices remain precisely the actual QSite quotient. The base-cell
and physical finite labels are honest equivalences, so the proved projection
fibers are unchanged and all actual clique-graph distances are preserved.
-/

namespace FractionalDimension.MetricTransport

theorem cliqueBlowup_base_iso_eq {V W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H≃gH') (π : V→W) :
    cliqueBlowup H π=cliqueBlowup H' (fun q => e (π q)) := by
  ext a b
  change (a≠b ∧ (π a=π b ∨ H.Adj (π a) (π b))) ↔
    (a≠b ∧ (e (π a)=e (π b) ∨ H'.Adj (e (π a)) (e (π b))))
  rw [e.injective.eq_iff,e.map_rel_iff]

end FractionalDimension.MetricTransport

namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes MetricTransport

/-- Exact physical/base relabeling leaves actual projection fiber counts intact. -/
theorem finiteFiber_reindex_card {V W : Type*} [Fintype V] {N M : ℕ}
    (eV : V≃Fin N) (eW : W≃Fin M) (f : V→W) (z : Fin M) :
    (Finset.univ.filter (fun q => eW (f (eV.symm q))=z)).card=
      (finiteFiber f (eW.symm z)).card := by
  classical
  apply Finset.card_bij (fun q _ => eV.symm q)
  · intro q hq
    have hf := (Finset.mem_filter.mp hq).2
    apply (mem_finiteFiber _ _ _).mpr
    exact eW.injective (hf.trans (eW.apply_symm_apply z).symm)
  · intro q _ r _ hqr
    exact eV.symm.injective hqr
  · intro q hq
    have hf := (mem_finiteFiber _ _ _).mp hq
    refine ⟨eV q,?_,eV.symm_apply_apply q⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,hf,
      Equiv.apply_symm_apply]

variable {I J U V R ZLoc F : Type*}

noncomputable def physicalFiniteSize (S : SubdivisionData) (ell : ℕ)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc] [Fintype F] : ℕ :=
  Fintype.card (QSite C S.length)

noncomputable def physicalFinitePlacement (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc] [Fintype F] :
    Fin (physicalFiniteSize S ell C)→Cell (IntegralSheet ell S) S.length :=
  fun q => qubitPlacement S ell a b C ((Fintype.equivFin (QSite C S.length)).symm q)

noncomputable def physicalCliqueGraph (S : SubdivisionData) (ell : ℕ)
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S)
    (C : TannerSquares (Bool×IntegralSheet ell S×U×V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool×IntegralSheet ell S×R×ZLoc) F)
    [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc] [Fintype F] :
    SimpleGraph (Fin (physicalFiniteSize S ell C)) :=
  cliqueBlowup (cellGraph S.ratios (integralPrefixEncoding ell S.ratios.length))
    (physicalFinitePlacement S ell a b C)

/-- The finite actual physical projection is surjective because the original
physical QSite placement was proved surjective, without padding. -/
theorem exact_physicalFinitePlacement_surjective
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    Function.Surjective (physicalFinitePlacement S ell a b C) := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  dsimp only
  intro c
  obtain ⟨q,hq⟩ := exact_qubitPlacement_surjective S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0 c
  refine ⟨Fintype.equivFin (QSite C S.length) q,?_⟩
  change qubitPlacement S ell a b C
    ((Fintype.equivFin (QSite C S.length)).symm ((Fintype.equivFin (QSite C S.length)) q))=c
  rw [Equiv.symm_apply_apply]
  exact hq

/-- The exact physical clique graph is finite, nonempty, and connected. -/
theorem exact_physicalCliqueGraph_connected
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I→IntegralSheet ell S) (b : J→IntegralSheet ell S) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    (physicalCliqueGraph S ell a b C).Connected := by
  apply cliqueBlowup_connected
  · exact exact_physicalFinitePlacement_surjective S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0
  · exact cellGraph_connected S (integralPrefixEncoding ell S.ratios.length)

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.MetricTransport.cliqueBlowup_base_iso_eq
#print axioms FractionalDimension.TannerPhysicalPlacement.finiteFiber_reindex_card
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physicalFinitePlacement_surjective
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physicalCliqueGraph_connected