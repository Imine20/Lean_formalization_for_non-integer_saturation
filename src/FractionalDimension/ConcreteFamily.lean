import FractionalDimension.PhysicalFamilyCover
import FractionalDimension.Minimum

/-!
# The actual original physical stabilizer family and designated presentation

The qubit count is exactly the cardinality of the original glued QSite type,
and the code is exactly the proved commuting subdivided physical CSS code.
The designated admissible presentation is the already proved original star
presentation, with its actual connected graph and uniform covering exponent.
No logical-distance or ConstructionInputs value is assumed or claimed here.
-/

namespace FractionalDimension.ConcreteFamily

open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision LocalCodes

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The stabilizer uses every and only actual physical subdivision data site.
Its commutation is the proved physical matrix commutation, not an input. -/
noncomputable def actualFamily
    (S : ℕ→SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ)→I→IntegralSheet ell (S m)) (b : (m : ℕ)→J→IntegralSheet ell (S m))
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0) : StabilizerFamily where
  n := fun m => Fintype.card (QSite
    (TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB) (S m).length)
  code := fun m => TannerSubdivision.subdividedCode (a m) (b m) invI invJ u v r z hA hB
    (S m).length (SubdivisionStarGraph.length_mod_two (S m))

section Data
variable (S : ℕ→SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ)→I→IntegralSheet ell (S m)) (b : (m : ℕ)→J→IntegralSheet ell (S m))
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "Actual" => actualFamily S ell a b invI invJ u v r z hA hB

@[simp] theorem actualFamily_n (m : ℕ) :
    (Actual).n m=Fintype.card (QSite
      (TannerSubdivision.exactSquares (a m) (b m) invI invJ u v r z hA hB) (S m).length) := rfl

@[simp] theorem actualFamily_code (m : ℕ) :
    (Actual).code m=TannerSubdivision.subdividedCode (a m) (b m) invI invJ u v r z hA hB
      (S m).length (SubdivisionStarGraph.length_mod_two (S m)) := rfl

/-- Every actual original physical row and the defined common-center pair
XORs generate the same actual stabilizer at each family index. -/
noncomputable def actualStarPresentation (m : ℕ) : GeneratingPresentation ((Actual).code m) :=
  SubdivisionStarGraph.starPresentation (S m) ell (a m) (b m) invI invJ u v r z hA hB

@[simp] theorem actualStarPresentation_eq (m : ℕ) :
    actualStarPresentation S ell a b invI invJ u v r z hA hB m=
      SubdivisionStarGraph.starPresentation (S m) ell (a m) (b m) invI invJ u v r z hA hB := rfl

section Balanced
variable {lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3≤lo) (horder : lo≤hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0≤theta) (ht1 : theta≤1) (ha : 0≤alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha=(CongruenceDigits.branching ell:ℝ))
    (hrecipe : S=fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v) (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (i0 : I) (j0 : J)

/-- An actual admissible presentation family for the actual original physical
stabilizer sequence, with connectedness proved from its concrete geometry. -/
noncomputable def specifiedPresentation : PresentationFamily Actual := fun m =>
  { presentation := actualStarPresentation S ell a b invI invJ u v r z hA hB m
    connected := balanced_star_family_connected S ell a b invI invJ u v r z hA hB
      hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0 m }

local notation "Specified" => specifiedPresentation S ell a b invI invJ u v r z hA hB
  hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0

/-- Admissibility adds its actual connectedness proof and retains the exact
already-defined generating presentation and every physical qubit label. -/
@[simp] theorem specifiedPresentation_presentation (m : ℕ) :
    (Specified m).presentation=actualStarPresentation S ell a b invI invJ u v r z hA hB m := rfl

@[simp] theorem specifiedPresentation_graph (m : ℕ) :
    (presentationGraphs Specified) m=
      (SubdivisionStarGraph.starPresentation (S m) ell (a m) (b m) invI invJ u v r z hA hB).graph := rfl

/-- The constructed admissible physical presentation has the all-real-scale
uniform covering exponent beta=alpha+2, without a covering input. -/
theorem specified_uniformCover :
    UniformCover (Actual).n (presentationGraphs Specified) (alpha+2) :=
  balanced_star_family_uniformCover S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0

/-- The actual presentation family is finite, nonempty, and connected. -/
theorem specified_connected : ConnectedFamily (Actual).n (presentationGraphs Specified) :=
  presentationGraphs_connected Specified

/-- Every original and pair-XOR listed generator has uniformly bounded weight
on the same actual physical family, with no locality filter in admissibility. -/
theorem specified_generator_weights :
    ∃ D : ℝ, 0<D ∧ ∀ m (j : Fin (Specified m).presentation.generatorCount),
      (pauliWeight ((Specified m).presentation.generator j):ℝ)≤D :=
  balanced_star_family_generator_weights S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0

/-- A concrete upper intrinsic-dimension certificate for the designated
presentation; the minimum's matching lower bound still needs distance. -/
theorem specified_assouad_le :
    AssouadDim (Actual).n (presentationGraphs Specified)≤((alpha+2:ℝ):EReal) :=
  AssouadDim_le_of_cover (specified_uniformCover S ell a b invI invJ u v r z hA hB
    hlo horder hlodd hhodd ht0 ht1 ha hgrowth hrecipe hu hv hr hz i0 j0)

end Balanced
end Data
end FractionalDimension.ConcreteFamily

#print axioms FractionalDimension.ConcreteFamily.actualFamily
#print axioms FractionalDimension.ConcreteFamily.actualStarPresentation
#print axioms FractionalDimension.ConcreteFamily.specifiedPresentation
#print axioms FractionalDimension.ConcreteFamily.specified_uniformCover
#print axioms FractionalDimension.ConcreteFamily.specified_connected
#print axioms FractionalDimension.ConcreteFamily.specified_generator_weights
#print axioms FractionalDimension.ConcreteFamily.specified_assouad_le