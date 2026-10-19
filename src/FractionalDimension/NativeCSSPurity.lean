import FractionalDimension.PhysicalCenterColor
import FractionalDimension.SameFamilyQuantum

/-!
Every generator of the actual native star list is pure X or pure Z. Actual
quotient-center parity discharges sector separation. Full-value-range witnesses
inherit purity without changing any generator value, graph, weight or participation.
No restriction is imposed on arbitrary presentations in the intrinsic minimum.
-/
namespace FractionalDimension.NativeCSSPurity
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open SameFamilyMain SameFamilyQuantum GammaConstructionData KPConstructionRows CSSHilbert
open scoped Classical
noncomputable section
universe u
set_option maxHeartbeats 2400000

/-- A pure CSS Pauli, including the identity. -/
def Pure {n : ℕ} (p : Pauli n) : Prop := p.1 = 0 ∨ p.2 = 0
/-- Purity of every listed value; no basis selection is involved. -/
def PurePresentation {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) : Prop := ∀ j, Pure (P.generator j)

/-- Full value-range preservation transfers purity to the SAME chosen list. -/
theorem pure_of_range_eq {n : ℕ} {C : BinaryStabilizer n}
    (P Q : GeneratingPresentation C) (h : Set.range Q.generator = Set.range P.generator)
    (hp : PurePresentation P) : PurePresentation Q := by
  intro j
  have hm : Q.generator j ∈ Set.range P.generator := h ▸ Set.mem_range_self j
  obtain ⟨i,hi⟩ := hm
  rw [← hi]
  exact hp i

/-- Finite relabeling retains purity of the original values and all actual pairs. -/
theorem starCompletion_pure {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V)
    (hp : PurePresentation P)
    (hs : ∀ i j, center i = center j → Pure (P.generator i + P.generator j)) :
    PurePresentation (P.starCompletion center) := by
  classical
  intro j
  change Pure (GeneratingPresentation.starGenerator P center
    ((Fintype.equivFin (Sum (Fin P.generatorCount) (GeneratingPresentation.StarPair P center))).symm j))
  cases h : (Fintype.equivFin (Sum (Fin P.generatorCount) (GeneratingPresentation.StarPair P center))).symm j with
  | inl i => exact hp i
  | inr ij => exact hs ij.val.1 ij.val.2 ij.property.1

/-- A concrete same-sector center map makes every named star generator CSS. -/
theorem namedStarPresentation_pure {X Q Z V : Type*}
    [Fintype X] [Fintype Q] [Fintype Z]
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX*HZ.transpose=0)
    (center : X ⊕ Z → V)
    (hsector : ∀ i j, center i = center j → i.isLeft = j.isLeft) :
    PurePresentation (FiniteCSS.namedStarPresentation HX HZ h center) := by
  unfold FiniteCSS.namedStarPresentation
  apply starCompletion_pure
  · intro i
    rw [FiniteCSS.namedPresentation_generator]
    cases hi : FiniteCSS.namedGeneratorLabel HX HZ h i <;>
      simp [Pure,FiniteCSS.namedRow]
  · intro i j hc
    rw [FiniteCSS.namedPresentation_generator,FiniteCSS.namedPresentation_generator]
    have hs := hsector (FiniteCSS.namedGeneratorLabel HX HZ h i)
      (FiniteCSS.namedGeneratorLabel HX HZ h j) hc
    cases hi : FiniteCSS.namedGeneratorLabel HX HZ h i <;>
      cases hj : FiniteCSS.namedGeneratorLabel HX HZ h j <;>
      simp_all [Pure,FiniteCSS.namedRow]

section Actual
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- Actual router and quotient parity prove purity; no color premise is supplied. -/
theorem actual_star_pure (S : SubdivisionData) (ell : ℕ)
    [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0) :
    PurePresentation (SubdivisionStarGraph.starPresentation S ell a b invI invJ u v r z hA hB) := by
  unfold SubdivisionStarGraph.starPresentation
  apply namedStarPresentation_pure
  intro i j hc
  apply same_center_same_sector S ell a b
    (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) i j
  cases i <;> cases j <;> exact hc

/-- Generic data version: every layer of the SAME actual family is pure CSS. -/
theorem actual_family_star_pure (S : ℕ → SubdivisionData) (ell : ℕ)
    [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ) → I → IntegralSheet ell (S m))
    (b : (m : ℕ) → J → IntegralSheet ell (S m))
    (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0) (m : ℕ) :
    PurePresentation (ConcreteFamily.actualStarPresentation S ell a b invI invJ u v r z hA hB m) :=
  actual_star_pure (S m) ell (a m) (b m) invI invJ u v r z hA hB
end Actual

/-- Upgrade the existing complete witness, retaining exactly its selected Q. -/
def CSSFullValueRangeWitness (C : StabilizerFamily) (P : PresentationFamily C) : Prop :=
  ∃ Q : (m : ℕ) → GeneratingPresentation (C.code m),
    (∀ m, Set.range (Q m).generator = Set.range (P m).presentation.generator) ∧
    (∀ m, (Q m).graph = (P m).presentation.graph) ∧
    (∀ m, Function.Injective (Q m).generator) ∧
    (∀ m, PurePresentation (Q m)) ∧
    (∃ H : ℝ, 0 < H ∧ ∀ m (j : Fin (Q m).generatorCount),
      (pauliWeight ((Q m).generator j) : ℝ) ≤ H) ∧
    (∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin (C.n m)),
      DistinctParticipation.participation (Q m) q ≤ K)

theorem full_range_css_upgrade {C : StabilizerFamily} {P : PresentationFamily C}
    (h : FullValueRangeWitness C P) (hp : ∀ m, PurePresentation (P m).presentation) :
    CSSFullValueRangeWitness C P := by
  obtain ⟨Q,hr,hg,hi,hw,hpart⟩ := h
  exact ⟨Q,hr,hg,hi,fun m => pure_of_range_eq (P m).presentation (Q m) (hr m) (hp m),hw,hpart⟩

section SameFamily
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024*D) ≃ Fin (1024*D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "M0" => ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

/-- Every original and appended generator of the actual SAME native P is CSS. -/
theorem native_presentation_pure (m : ℕ) : PurePresentation (P0 m).presentation :=
  actual_family_star_pure R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
    W.rows.orthogonal_A W.rows.orthogonal_B m

/-- Purity holds for ANY already-selected Q preserving the ENTIRE native value range. -/
theorem same_selected_Q_pure
    (Q : (m : ℕ) → GeneratingPresentation ((C0).code m))
    (hrange : ∀ m, Set.range (Q m).generator = Set.range (P0 m).presentation.generator) :
    ∀ m, PurePresentation (Q m) :=
  fun m => pure_of_range_eq (P0 m).presentation (Q m) (hrange m)
    (native_presentation_pure hb R D W a b invI invJ m)

/-- The main joint result's own complete-range witness is upgraded with CSS purity. -/
theorem same_family_joint_css
    (construction : ConstructionInputs C0 beta)
    (joint : JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length)) :
    (∀ m, PurePresentation (P0 m).presentation) ∧ CSSFullValueRangeWitness C0 P0 := by
  have hp := native_presentation_pure hb R D W a b invI invJ
  exact ⟨hp,full_range_css_upgrade joint.complete_range hp⟩

/-- A callable corollary on the already-selected quantum family: retain both
original joint conclusions and actual Hilbert interpretation while adding purity.
No factory, recipe, generator-range or spectral witness is chosen again. -/
theorem quantum_family_css_of_joint
    (construction : ConstructionInputs C0 beta)
    (joint : JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length))
    (quantum : QuantumInterpretation M0 construction.has_logical) :
    JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length) ∧
    QuantumInterpretation M0 construction.has_logical ∧
    (∀ m, PurePresentation (P0 m).presentation) ∧ CSSFullValueRangeWitness C0 P0 :=
  ⟨joint,quantum,same_family_joint_css hb R D W a b invI invJ construction joint⟩
end SameFamily
end
end FractionalDimension.NativeCSSPurity
