import FractionalDimension.NativeCSSPurity
import FractionalDimension.FullRangeGeneratorCount

/-! Simultaneous LDPC witness on the already selected actual quantum family.
Every native generator VALUE is retained. One chosen Q carries graph equality,
purity, weight, participation and a linear number of generators at once.
Arbitrary presentations in the intrinsic infimum remain unrestricted. -/
namespace FractionalDimension.SameFamilyFullLDPC
open NativeCSSPurity FullRangeGeneratorCount
open SameFamilyMain SameFamilyQuantum GammaConstructionData CarrierGeometry CarrierRouter
open KPConstructionRows TannerPhysicalPlacement ActualParameterScales CSSHilbert
open scoped Classical BigOperators
noncomputable section
universe u
set_option maxHeartbeats 2400000

/-- Logical nonvacuity rules out zero physical qubits without a dimension certificate. -/
theorem qubits_pos_of_hasLogical {n : ℕ} (C : BinaryStabilizer n) (h : C.HasLogical) :
    0 < n := by
  cases n with
  | zero =>
    obtain ⟨p,hp⟩ := h
    have hz : p = 0 := Subsingleton.elim _ _
    exact False.elim (hp.2 (hz.symm ▸ C.stabilizer.zero_mem))
  | succ n => exact Nat.succ_pos _

/-- Uniform constants precede every layer. The complete value range includes
all original and appended values, and the identity when originally present. -/
def FullLDPCValueRangeWitness (C : StabilizerFamily) (P : PresentationFamily C) : Prop :=
  ∃ Q : (m : ℕ) → GeneratingPresentation (C.code m), ∃ H : ℝ, ∃ K : ℕ,
    0 < H ∧ 0 < K ∧
    (∀ m, Set.range (Q m).generator = Set.range (P m).presentation.generator) ∧
    (∀ m, (Q m).graph = (P m).presentation.graph) ∧
    (∀ m, Function.Injective (Q m).generator) ∧
    (∀ m, PurePresentation (Q m)) ∧
    (∀ m, (Q m).generatorCount ≤ C.n m*(K+1)) ∧
    (∀ m (j : Fin (Q m).generatorCount), (pauliWeight ((Q m).generator j) : ℝ) ≤ H) ∧
    (∀ m (q : Fin (C.n m)), DistinctParticipation.participation (Q m) q ≤ K)

/-- Select Q once from the existing full-range witness; all upgrades use THAT Q. -/
theorem full_ldpc_upgrade {C : StabilizerFamily} {P : PresentationFamily C}
    (h : FullValueRangeWitness C P) (hpure : ∀ m, PurePresentation (P m).presentation)
    (hlog : ∀ m, (C.code m).HasLogical) : FullLDPCValueRangeWitness C P := by
  obtain ⟨Q,hr,hg,hi,hw,K,hK,hpart⟩ := h
  obtain ⟨H,hH,hweight⟩ := hw
  refine ⟨Q,H,K,hH,hK,hr,hg,hi,?_,?_,hweight,hpart⟩
  · intro m
    exact pure_of_range_eq (P m).presentation (Q m) (hr m) (hpure m)
  · intro m
    exact generatorCount_le_linear (Q m) (hi m) K (hpart m)
      (qubits_pos_of_hasLogical (C.code m) (hlog m))

section SameFamily
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta) (D : ℕ) (W : Witness D)
  (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
  (invI invJ : Fin (1024*D) ≃ Fin (1024*D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "M0" => CSSHilbert.ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
local notation "P0" => ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ

/-- The SAME original family has a simultaneous full-range linear-size CSS witness. -/
theorem same_family_full_ldpc (construction : ConstructionInputs C0 beta)
    (joint : JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length)) :
    (∀ m, PurePresentation (P0 m).presentation) ∧ FullLDPCValueRangeWitness C0 P0 := by
  have hp := NativeCSSPurity.native_presentation_pure hb R D W a b invI invJ
  exact ⟨hp,full_ldpc_upgrade joint.complete_range hp construction.has_logical⟩

/-- Keep all original parameter/minimum/geometry and actual Hilbert conclusions,
then append the simultaneous LDPC witness; no factory or family is selected again. -/
theorem quantum_family_full_ldpc_of_joint (construction : ConstructionInputs C0 beta)
    (joint : JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length))
    (quantum : QuantumInterpretation M0 construction.has_logical) :
    JointConclusions.{u} M0 P0 beta construction (fun m => (R.S m).length) ∧
    QuantumInterpretation M0 construction.has_logical ∧
    (∀ m, PurePresentation (P0 m).presentation) ∧ FullLDPCValueRangeWitness C0 P0 :=
  ⟨joint,quantum,same_family_full_ldpc hb R D W a b invI invJ construction joint⟩
end SameFamily
end
end FractionalDimension.SameFamilyFullLDPC