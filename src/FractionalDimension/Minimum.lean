import FractionalDimension.ExternalInputs
import FractionalDimension.ExponentGap

/-!
# Minimum intrinsic dimension over every connected generating presentation

The minimum is an infimum in EReal, so infinite-dimensional alternatives are
retained. All geometric and coding imports are explicit theorem parameters.
-/

open Filter

namespace FractionalDimension

/-- The fixed physical-qubit sequence and its stabilizer spaces. -/
structure StabilizerFamily where
  n : ℕ → ℕ
  code : (m : ℕ) → BinaryStabilizer (n m)

/-- All connected generating presentations of the full fixed stabilizer groups.
There are no further restrictions on the listed rows. -/
abbrev PresentationFamily (C : StabilizerFamily) :=
  (m : ℕ) → AdmissiblePresentation (C.code m)

def presentationGraphs {C : StabilizerFamily} (P : PresentationFamily C) :
    (m : ℕ) → SimpleGraph (Fin (C.n m)) :=
  fun m => (P m).graph

theorem presentationGraphs_connected {C : StabilizerFamily}
    (P : PresentationFamily C) :
    ConnectedFamily C.n (presentationGraphs P) :=
  fun m => (P m).graph_connected

/-- The actual infimum over all admissible connected presentation families. -/
noncomputable def minimumIntrinsicDimension (C : StabilizerFamily) : EReal :=
  ⨅ P : PresentationFamily C, AssouadDim C.n (presentationGraphs P)

/-- Construction data outside this first reduction.
The distance lower bound is eventual, matching asymptotic parameter claims.
The specified graph's upper covering bound supplies an actual admissible witness. -/
structure ConstructionInputs (C : StabilizerFamily) (beta : ℝ) where
  beta_gt_two : 2 < beta
  size_tends_to_infinity : Tendsto C.n atTop atTop
  distance : ℕ → ℕ
  has_logical : ∀ m, (C.code m).HasLogical
  distance_certified : ∀ m, (C.code m).DistanceAtLeast (distance m)
  distance_lower : ∃ a : ℝ, 0 < a ∧
    ∀ᶠ m in atTop,
      a * (C.n m : ℝ) ^ (1 - 1 / beta) ≤ (distance m : ℝ)
  specified : PresentationFamily C
  specified_cover : UniformCover C.n (presentationGraphs specified) beta

/-- Any actual upper-cover exponent greater than one is at least beta. -/
theorem cover_exponent_ge_beta
    (external : ExternalInputs) {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta)
    (P : PresentationFamily C) (s : ℝ)
    (hs : 1 < s) (hcover : UniformCover C.n (presentationGraphs P) s) :
    beta ≤ s := by
  have hspos : 0 < s := lt_trans zero_lt_one hs
  have hinvpos : 0 < 1 / s := one_div_pos.mpr hspos
  have hinvlt : 1 / s < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hs
  have hcpos : 0 < 1 - 1 / s := sub_pos.mpr hinvlt
  have hclt : 1 - 1 / s < 1 := by linarith
  have hsep : HereditarySeparators C.n (presentationGraphs P) (1 - 1 / s) :=
    external.assouad_separator C.n (presentationGraphs P) s hs hcover
  obtain ⟨A, hA, hupper⟩ :=
    external.bgkl_distance C.n C.code construction.distance
      (fun m => (P m).presentation) (1 - 1 / s)
      construction.has_logical construction.distance_certified hcpos hclt hsep
  exact beta_le_of_eventually_distance_bounds C.n
    (fun m => (construction.distance m : ℝ)) beta s
    construction.size_tends_to_infinity construction.beta_gt_two hs
    construction.distance_lower ⟨A, hA, Eventually.of_forall hupper⟩

/-- Every connected presentation has dimension at least beta, even if its
dimension is infinite or its infimum exponent is not attained. -/
theorem all_presentations_dimension_lower
    (external : ExternalInputs) {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) (P : PresentationFamily C) :
    (beta : EReal) ≤ AssouadDim C.n (presentationGraphs P) := by
  apply le_AssouadDim_of_no_small_exponent (by linarith [construction.beta_gt_two])
  intro s hs hsbeta hcover
  exact (not_lt_of_ge
    (cover_exponent_ge_beta external construction P s hs hcover)) hsbeta

/-- The specified presentation attains the target dimension. -/
theorem specified_dimension_eq
    (external : ExternalInputs) {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) :
    AssouadDim C.n (presentationGraphs construction.specified) = (beta : EReal) := by
  apply le_antisymm
  · exact AssouadDim_le_of_cover construction.specified_cover
  · exact all_presentations_dimension_lower external construction construction.specified

/-- The requested core equality, quantified over every connected presentation
of the same full stabilizer groups, including arbitrary redundant mixed rows. -/
theorem minimumIntrinsicDimension_eq
    (external : ExternalInputs) {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) :
    minimumIntrinsicDimension C = (beta : EReal) := by
  apply le_antisymm
  · exact (iInf_le (fun P : PresentationFamily C =>
      AssouadDim C.n (presentationGraphs P)) construction.specified).trans
      (AssouadDim_le_of_cover construction.specified_cover)
  · exact le_iInf (fun P => all_presentations_dimension_lower external construction P)

/-- Equality plus an explicit minimizing presentation, without assuming the
infimum over either exponents or presentations is attained in general. -/
theorem minimumIntrinsicDimension_eq_and_attained
    (external : ExternalInputs) {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) :
    minimumIntrinsicDimension C = (beta : EReal) ∧
      ∃ P : PresentationFamily C,
        AssouadDim C.n (presentationGraphs P) = (beta : EReal) :=
  ⟨minimumIntrinsicDimension_eq external construction,
    construction.specified, specified_dimension_eq external construction⟩

end FractionalDimension