import FractionalDimension.ConcreteFamily
import FractionalDimension.CompletedExternalInputs
import FractionalDimension.DistinctParticipation
import FractionalDimension.ActualPhysicalBallDiameter

/-!
Fixed-parameter completion for the SAME original physical stabilizer family.
The actual ConstructionInputs is required only for the dimension lower bound.
No new balanced-parameter or spectral witness is selected in this module.
-/
namespace FractionalDimension.FixedNativeStarCompletion
open scoped BigOperators
open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes
open CliqueBlowupSpheres
noncomputable section

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
  (S : ℕ → SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
  (a : (m : ℕ) → I → IntegralSheet ell (S m))
  (b : (m : ℕ) → J → IntegralSheet ell (S m))
  (invI : I ≃ I) (invJ : J ≃ J)
  (u : U → I → F2) (v : V → J → F2)
  (r : R → I → F2) (z : ZLoc → J → F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
  (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
  {lo hi : ℕ} {theta alpha : ℝ}
  (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
  (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
  (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (CongruenceDigits.branching ell : ℝ))
  (hrecipe : S = fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
  (hu : RowsFullSupport u) (hv : RowsFullSupport v)
  (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J)

include hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0

local notation "Actual" => ConcreteFamily.actualFamily S ell a b invI invJ u v r z hA hB
local notation "Native" => ConcreteFamily.specifiedPresentation S ell a b invI invJ u v r z hA hB
  hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0
local notation "Star" => ConcreteFamily.actualStarPresentation S ell a b invI invJ u v r z hA hB

/-- The actual native star family attains beta, even when the ConstructionInputs
record designates some other covering presentation of the SAME code family. -/
theorem native_assouad_dimension
    (construction : ConstructionInputs Actual (alpha + 2)) :
    AssouadDim (Actual).n (presentationGraphs Native) = ((alpha + 2 : ℝ) : EReal) := by
  apply le_antisymm
  · exact ConcreteFamily.specified_assouad_le S ell a b invI invJ u v r z hA hB
      hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0
  · exact all_presentations_dimension_lower externalInputs_proved construction Native

/-- Keep every distinct original and common-center-pair generator value,
with EXACT graph preservation and uniform weight and participation bounds.
No independent basis selection or locality filter is introduced. -/
theorem native_full_range_witness :
    ∃ Q : (m : ℕ) → GeneratingPresentation ((Actual).code m),
      (∀ m, Set.range (Q m).generator = Set.range (Star m).generator) ∧
      (∀ m, (Q m).graph = (Star m).graph) ∧
      (∀ m, Function.Injective (Q m).generator) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ m (j : Fin (Q m).generatorCount),
        (pauliWeight ((Q m).generator j) : ℝ) ≤ D) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin ((Actual).n m)),
        DistinctParticipation.participation (Q m) q ≤ K) := by
  apply DistinctParticipation.full_range_witness_from_cover Star
  exact ConcreteFamily.specified_uniformCover S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0

omit ha

/-- These constants precede ALL family indices, qubits and positive integer
radii. The upper bound is global; the lower bound extends through half side.
Every graph, fiber, routing and sphere bound is proved in the actual model. -/
theorem native_uniform_sphere_constants (hell : 0 < ell) (haPos : 0 < alpha) :
    ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
      ∀ m (q : Fin ((Actual).n m)) (rad : ℕ), 1 ≤ rad →
        ((sphere (Star m).graph q rad).card : ℝ) ≤ Cs * (rad : ℝ) ^ (alpha + 1) ∧
        (rad ≤ ((S m).length - 1) / 2 →
          cs * (rad : ℝ) ^ (alpha + 1) ≤ ((sphere (Star m).graph q rad).card : ℝ)) := by
  let cs := allSphereLower lo hi alpha
  let ν := physicalFiberBound (I:=I) (J:=J) (U:=U) (V:=V) (R:=R) (ZLoc:=ZLoc)
  let Cs := (ν : ℝ) * (allSphereUpper lo hi (CongruenceDigits.branching ell) alpha + 1)
  have hbpos : 0 < CongruenceDigits.branching ell := by
    unfold CongruenceDigits.branching
    positivity
  obtain ⟨hcs,hCs0⟩ := allSphere_constants_pos lo hi (CongruenceDigits.branching ell)
    alpha (by omega) (by omega) hbpos
  have hν : 0 < (ν : ℝ) := by
    exact_mod_cast physicalFiberBound_pos u v r z hu hv hr hz i0 j0
  refine ⟨cs,Cs,hcs,mul_pos hν (by linarith),?_⟩
  intro m q rad hrad
  have hSm : S m = balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd :=
    congrFun hrecipe m
  have h := balanced_actual_star_sphere_bounds (S m) ell (a m) (b m) invI invJ u v r z hA hB
    hell hlo horder hlodd hhodd ht0 ht1 haPos hgrowth m hSm hu hv hr hz i0 j0 q rad hrad
  set_option backward.isDefEq.respectTransparency false in
    simpa only [ConcreteFamily.actualStarPresentation,cs,Cs,ν,physicalFiberBound,Nat.cast_mul,Nat.cast_ofNat] using h

include ha

/-- A single fixed-parameter result on the native presentation, its complete
range-preserving bounded-participation witness, and its SAME physical spheres.
ConstructionInputs supplies coding lower-bound data; native geometry is proved independently. -/
theorem native_star_completion (hell : 0 < ell) (haPos : 0 < alpha)
    (construction : ConstructionInputs Actual (alpha + 2)) :
    AssouadDim (Actual).n (presentationGraphs Native) = ((alpha + 2 : ℝ) : EReal) ∧
    ∃ Q : (m : ℕ) → GeneratingPresentation ((Actual).code m),
      (∀ m, Set.range (Q m).generator = Set.range (Star m).generator) ∧
      (∀ m, (Q m).graph = (Star m).graph) ∧
      (∀ m, Function.Injective (Q m).generator) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ m (j : Fin (Q m).generatorCount),
        (pauliWeight ((Q m).generator j) : ℝ) ≤ D) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ m (q : Fin ((Actual).n m)),
        DistinctParticipation.participation (Q m) q ≤ K) ∧
      ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
        ∀ m (q : Fin ((Actual).n m)) (rad : ℕ), 1 ≤ rad →
          ((sphere (Star m).graph q rad).card : ℝ) ≤ Cs * (rad : ℝ) ^ (alpha + 1) ∧
          (rad ≤ ((S m).length - 1) / 2 →
            cs * (rad : ℝ) ^ (alpha + 1) ≤ ((sphere (Star m).graph q rad).card : ℝ)) := by
  refine ⟨native_assouad_dimension S ell a b invI invJ u v r z hA hB hlo horder hlodd hhodd
    ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0 construction,?_⟩
  obtain ⟨Q,hRange,hGraph,hInject,hWeight,hPart⟩ := native_full_range_witness S ell a b
    invI invJ u v r z hA hB hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0
  refine ⟨Q,hRange,hGraph,hInject,hWeight,hPart,?_⟩
  exact native_uniform_sphere_constants S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 hgrowth hrecipe hu hv hr hz i0 j0 hell haPos

end
end FractionalDimension.FixedNativeStarCompletion
