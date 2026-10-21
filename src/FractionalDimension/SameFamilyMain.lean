import FractionalDimension.ActualLocalizedPhysicalScale
import FractionalDimension.FixedNativeStarCompletion
import FractionalDimension.ActualOperatorMinimum
import FractionalDimension.ActualPhysicalBallDiameter
import FractionalDimension.OperatorLocalized

/-!
One simultaneous conclusion for one original-Gamma physical CSS family.

This leaf selects the numerical recipe, local-code witness and all occurrence
maps only once. The matrix-to-stabilizer identity is definitional. The native
presentation is retained explicitly, without identifying it with the possibly
different presentation stored in ConstructionInputs.

ConstructionInputs is the complete coding/covering record, including logical
existence, growth and distance data; it is not merely a distance hypothesis.
The final existence theorem derives that record and all parameter conclusions
from the genuine uniform ambient Poincare premise. Existence of this ambient
gap is not proved here. This draft has not yet been compiled or audited.
-/
namespace FractionalDimension.SameFamilyMain
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open CliqueBlowupSpheres
open scoped Classical
noncomputable section
universe u
set_option maxHeartbeats 2400000

/-- Every distinct value of the native list, including its original rows and
common-center pair rows, is retained; no basis or locality filter is applied. -/
def FullValueRangeWitness (C : StabilizerFamily) (P : PresentationFamily C) : Prop :=
  ∃ Q : (m : ℕ) → GeneratingPresentation (C.code m),
    (∀ m, Set.range (Q m).generator = Set.range (P m).presentation.generator) ∧
    (∀ m, (Q m).graph = (P m).presentation.graph) ∧
    (∀ m, Function.Injective (Q m).generator) ∧
    (∃ H : ℝ, 0 < H ∧ ∀ m (j : Fin (Q m).generatorCount),
      (pauliWeight ((Q m).generator j) : ℝ) ≤ H) ∧
    (∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin (C.n m)),
      DistinctParticipation.participation (Q m) q ≤ K)

/-- The constants precede all layers, physical points and positive radii.
The lower ball range is the actual graph diameter, with no metric certificate. -/
structure NativeGeometry (C : StabilizerFamily) (P : PresentationFamily C)
    (L : ℕ → ℕ) (beta : ℝ) : Prop where
  spheres : ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
    ∀ m (q : Fin (C.n m)) (rad : ℕ), 1 ≤ rad →
      ((sphere (P m).presentation.graph q rad).card : ℝ) ≤ Cs*(rad : ℝ)^(beta-1) ∧
      (rad ≤ (L m-1)/2 →
        cs*(rad : ℝ)^(beta-1) ≤ ((sphere (P m).presentation.graph q rad).card : ℝ))
  balls_and_diameter : ∃ cb Cb : ℝ, 0 < cb ∧ 0 < Cb ∧
    ∀ m, (P m).presentation.graph.Connected ∧
      L m-1 ≤ (P m).presentation.graph.diam ∧
      (P m).presentation.graph.diam ≤ 5*L m ∧
      (1 ≤ m → (L m : ℝ)/2 ≤ ((P m).presentation.graph.diam : ℝ)) ∧
      ∀ (q : Fin (C.n m)) (rad : ℕ), 1 ≤ rad →
        ((ball (P m).presentation.graph q rad).card : ℝ) ≤ Cb*(rad : ℝ)^beta ∧
        (rad ≤ (P m).presentation.graph.diam →
          cb*(rad : ℝ)^beta ≤ ((ball (P m).presentation.graph q rad).card : ℝ))

/-- Lift this exact finite binary presentation into any operator-index universe.
Actual subgroup generation and exact operator supports are already proved by
the two existing lift interfaces; they are not additional inputs. -/
def operatorLift {M : CSSMatrixFamily} (P : PresentationFamily M.toStabilizerFamily) :
    OperatorPresentationFamily.{u} M :=
  OperatorPresentationFamily.ofPhysical
    (PhysicalPresentationFamily.ofIndexed (IndexedPresentationFamily.ofPresentationFamily.{u} P))

theorem operatorLift_graphs {M : CSSMatrixFamily}
    (P : PresentationFamily M.toStabilizerFamily) :
    (operatorLift.{u} P).graphs = presentationGraphs P := by
  simp only [operatorLift, OperatorPresentationFamily.ofPhysical_graphs_eq,
    PhysicalPresentationFamily.ofIndexed_graphs_eq, IndexedPresentationFamily.lifted_graphs_eq]
  rfl

/-- The physical-scale proposition depends on the presentation only through its
actual graph. This transports the SAME native application to its operator lift,
without equating ConstructionInputs.specified with the native presentation. -/
theorem localizedApplication_congr_graphs {C : StabilizerFamily}
    {P Q : PresentationFamily C} {beta : ℝ}
    {h : ∀ m, (C.code m).HasLogical} {L : ℕ → ℕ}
    (he : presentationGraphs P = presentationGraphs Q) :
    ActualLocalizedPhysicalScale.LocalizedApplication C P beta h L ↔
      ActualLocalizedPhysicalScale.LocalizedApplication C Q beta h L := by
  have hp (m : ℕ) : (P m).presentation.graph = (Q m).presentation.graph := congrFun he m
  constructor
  · rintro ⟨cs,Cs,Cd,eta,A,B,hcs,hCs,hCd,heta,hA,hB,hd,hshell,heup,hesmall,hrest⟩
    refine ⟨cs,Cs,Cd,eta,A,B,hcs,hCs,hCd,heta,hA,hB,hd,?_,heup,hesmall,hrest⟩
    intro m q rad hrad hrange
    simpa only [← hp m] using hshell m q rad hrad hrange
  · rintro ⟨cs,Cs,Cd,eta,A,B,hcs,hCs,hCd,heta,hA,hB,hd,hshell,heup,hesmall,hrest⟩
    refine ⟨cs,Cs,Cd,eta,A,B,hcs,hCs,hCd,heta,hA,hB,hd,?_,heup,hesmall,hrest⟩
    intro m q rad hrad hrange
    simpa only [hp m] using hshell m q rad hrad hrange

/-- All fields are conclusions. The minimum and universal lower bound range over
ALL actual generating operator lists, including infinite repetition and mixed,
nonlocal or high-weight rows. The geometry fields concern the fixed native graph. -/
structure JointConclusions (M : CSSMatrixFamily)
    (P : PresentationFamily M.toStabilizerFamily) (beta : ℝ)
    (construction : ConstructionInputs M.toStabilizerFamily beta) (L : ℕ → ℕ) : Prop where
  parameters : Consequences M.toStabilizerFamily beta construction.has_logical
    (fun m => (L m : ℝ))
  minimum_binary : minimumIntrinsicDimension M.toStabilizerFamily = (beta : EReal)
  native_dimension : AssouadDim M.n (presentationGraphs P) = (beta : EReal)
  complete_range : FullValueRangeWitness M.toStabilizerFamily P
  native_geometry : NativeGeometry M.toStabilizerFamily P L beta
  minimum_operators : minimumOperatorIntrinsicDimension.{u} M = (beta : EReal)
  every_operator_lower : ∀ Q : OperatorPresentationFamily.{u} M,
    (beta : EReal) ≤ AssouadDim M.n Q.graphs
  native_localized : ActualLocalizedPhysicalScale.LocalizedApplication
    M.toStabilizerFamily P beta construction.has_logical L
  operator_lift_graph : (operatorLift.{u} P).graphs = presentationGraphs P
  operator_lift_attains : AssouadDim M.n (operatorLift.{u} P).graphs = (beta : EReal)
  operator_lift_localized : ActualLocalizedPhysicalScale.LocalizedApplication
    M.toStabilizerFamily (OperatorLocalized.finitePresentation (operatorLift.{u} P))
    beta construction.has_logical L

section FixedRecipe
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta)
    (D : ℕ) (W : Witness D)
    (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
    (invI invJ : Fin (1024*D) ≃ Fin (1024*D))
local notation "SameCode" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "SameMatrices" => ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "SameNative" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

/-- Instantiate the already proved completion at THIS recipe, rather than using
an independent existential recipe or ConstructionInputs.specified. -/
theorem native_dimension_range_and_spheres
    (construction : ConstructionInputs SameCode beta) :
    AssouadDim (SameCode).n (presentationGraphs SameNative) = (beta : EReal) ∧
    FullValueRangeWitness SameCode SameNative ∧
    ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
      ∀ m (q : Fin ((SameCode).n m)) (rad : ℕ), 1 ≤ rad →
        ((sphere (SameNative m).presentation.graph q rad).card : ℝ) ≤ Cs*(rad : ℝ)^(beta-1) ∧
        (rad ≤ ((R.S m).length-1)/2 →
          cs*(rad : ℝ)^(beta-1) ≤ ((sphere (SameNative m).presentation.graph q rad).card : ℝ)) := by
  let i0 : Fin (1024*D) := ⟨0,by have := W.positive; omega⟩
  have horder : R.lo ≤ R.hi := by have := R.hi_eq; omega
  have he : (beta-2)+2 = beta := by ring
  have hc : ConstructionInputs SameCode ((beta-2)+2) := by simpa only [he] using construction
  obtain ⟨hdim,Q,hRange,hGraph,hInject,hWeight,hPart,cs,Cs,hcs,hCs,hshell⟩ :=
    FixedNativeStarCompletion.native_star_completion R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      R.lo_ge horder R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one
      (by linarith : 0 ≤ beta-2) R.growth rfl
      W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0
      R.ell_pos (by linarith : 0 < beta-2) hc
  refine ⟨?_,⟨Q,?_,?_,hInject,hWeight,hPart⟩,cs,Cs,hcs,hCs,?_⟩
  · simpa only [ActualLocalizedPhysicalScale.nativePresentation,he] using hdim
  · simpa only [ActualLocalizedPhysicalScale.nativePresentation,ConcreteFamily.specifiedPresentation]
      using hRange
  · simpa only [ActualLocalizedPhysicalScale.nativePresentation,ConcreteFamily.specifiedPresentation]
      using hGraph
  · have hexp : (beta-2)+1 = beta-1 := by ring
    simpa only [ActualLocalizedPhysicalScale.nativePresentation,ConcreteFamily.specifiedPresentation,
      hexp] using hshell

/-- All-radius ball constants and actual diameter bounds for THIS same recipe.
The m=0 prefix is kept; only the supplementary L/2 lower estimate requires m≥1. -/
theorem native_ball_diameter_constants :
    ∃ cb Cb : ℝ, 0 < cb ∧ 0 < Cb ∧
      ∀ m, (SameNative m).presentation.graph.Connected ∧
        (R.S m).length-1 ≤ (SameNative m).presentation.graph.diam ∧
        (SameNative m).presentation.graph.diam ≤ 5*(R.S m).length ∧
        (1 ≤ m → ((R.S m).length : ℝ)/2 ≤ ((SameNative m).presentation.graph.diam : ℝ)) ∧
        ∀ (q : Fin ((SameCode).n m)) (rad : ℕ), 1 ≤ rad →
          ((ball (SameNative m).presentation.graph q rad).card : ℝ) ≤ Cb*(rad : ℝ)^beta ∧
          (rad ≤ (SameNative m).presentation.graph.diam →
            cb*(rad : ℝ)^beta ≤ ((ball (SameNative m).presentation.graph q rad).card : ℝ)) := by
  let i0 : Fin (1024*D) := ⟨0,by have := W.positive; omega⟩
  have horder : R.lo ≤ R.hi := by have := R.hi_eq; omega
  obtain ⟨cb,Cb,hcb,hCb,hall⟩ :=
    ActualPhysicalBallDiameter.balanced_actual_star_ball_diameter_constants R.ell invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0
      R.lo_ge horder R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one
      (by linarith : 0 ≤ beta-2) R.growth
  refine ⟨cb,Cb,hcb,hCb,?_⟩
  intro m
  have hh := hall m (a m) (b m)
  have hexp : (beta-2)+2 = beta := by ring
  set_option backward.isDefEq.respectTransparency false in
    simpa only [ActualLocalizedPhysicalScale.nativePresentation,ConcreteFamily.specifiedPresentation,
      ConcreteFamily.actualStarPresentation,ConcreteFamily.actualFamily_n,Recipe.S,hexp] using hh

/-- Assembly from the actual coding record and actual ordinary-distance
consequences for the same family. The final theorem below derives both inputs. -/
theorem fixed_joint_conclusions
    (construction : ConstructionInputs SameCode beta)
    (parameters : Consequences SameCode beta construction.has_logical
      (fun m => ((R.S m).length : ℝ))) :
    JointConclusions.{u} SameMatrices SameNative beta construction (fun m => (R.S m).length) := by
  obtain ⟨hdim,hRange,hspheres⟩ := native_dimension_range_and_spheres hb R D W a b invI invJ construction
  have hballs := native_ball_diameter_constants hb R D W a b invI invJ
  have hlocal := ActualLocalizedPhysicalScale.native_localized_application
    hb R D W a b invI invJ construction parameters
  have hlift := operatorLift_graphs.{u} (M:=SameMatrices) SameNative
  have hcompressed :
      presentationGraphs (OperatorLocalized.finitePresentation (operatorLift.{u} (M:=SameMatrices) SameNative)) =
        presentationGraphs SameNative :=
    (OperatorLocalized.finitePresentation_graphs _).trans hlift
  refine {
    parameters := parameters
    minimum_binary := minimumIntrinsicDimension_eq_without_external_inputs construction
    native_dimension := hdim
    complete_range := hRange
    native_geometry := ⟨hspheres,hballs⟩
    minimum_operators := minimumOperatorIntrinsicDimension_eq construction
    every_operator_lower := fun Q => all_operator_presentations_dimension_lower (M := SameMatrices) construction Q
    native_localized := hlocal
    operator_lift_graph := hlift
    operator_lift_attains := ?_
    operator_lift_localized := (localizedApplication_congr_graphs hcompressed).mpr hlocal }
  change AssouadDim (SameCode).n (operatorLift.{u} (M:=SameMatrices) SameNative).graphs = (beta : EReal)
  set_option backward.isDefEq.respectTransparency false in
    simpa only [hlift] using hdim
end FixedRecipe

/-- Select ONE original-Gamma physical CSS family with every simultaneous
conclusion above. The uniform actual ambient Poincare gap remains the sole
analytic premise. No coding, minimum, geometry, scale or local-kernel certificate
is assumed. The matrix identity retains the exact physical Fin qubit labels. -/
theorem exists_same_family_main {beta : ℝ} (hb : 2 < beta)
    {J : Type*} [Fintype J] [Nonempty J]
    (a0 : J → TowerSchreier.ZSL) (inv0 : J → J)
    (hi : Function.Involutive inv0) (ha : ∀ j, a0 (inv0 j) = (a0 j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ t, Schreier.Poincare
      (fun j => CongruenceTower.integerReduction t (a0 j)) g) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024*D) ≃ Fin (1024*D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let M := ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let P := ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) ∧
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) := by
  obtain ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,parameters,_hmin,_P,_hP⟩ :=
    AmbientGapActualParameters.exists_actual_parameters_and_saturation hb a0 inv0 hi ha g hg ambient
  exact ⟨R,D,W,a,b,invI,invJ,rfl,density,hdensity,construction,hformula,
    fixed_joint_conclusions.{u} hb R D W a b invI invJ construction parameters⟩

end
end FractionalDimension.SameFamilyMain
