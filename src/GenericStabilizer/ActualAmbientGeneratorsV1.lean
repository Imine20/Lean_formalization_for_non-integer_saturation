import GenericStabilizer.ActualGeneratorGraphLocalizedV1

/-!
SOURCE_NOT_COMPILED. The end-user family is ambient-valued and has any index
universe. Its sole generation equation derives membership and the lifted family.
All operator values and the entire graph are preserved; no basis is selected.
The physical localized bound retains every original geometry/scale hypothesis.
-/
namespace GenericStabilizer.PhysicalPauliSubgroup
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
universe u
variable {n : ℕ} (H : PhysicalPauliSubgroup n)

/-- Ambient generation itself proves membership of every supplied occurrence. -/
theorem ambient_generator_mem {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) (i : ι) : g i ∈ H.group := by
  rw [← hgen]
  exact Subgroup.subset_closure (Set.mem_range_self i)

/-- No caller-supplied membership certificate is needed for this lift. -/
def liftedGenerator {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) : ι → H.group :=
  fun i => ⟨g i, H.ambient_generator_mem g hgen i⟩

@[simp] theorem liftedGenerator_coe {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) (i : ι) :
    (H.liftedGenerator g hgen i : OperatorUnits n) = g i := rfl

/-- The original ambient operator VALUE range is retained exactly. -/
theorem liftedGenerator_range {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Set.range (fun i => (H.liftedGenerator g hgen i : OperatorUnits n)) = Set.range g := rfl

theorem liftedGenerator_generates {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Subgroup.closure (Set.range (fun i => (H.liftedGenerator g hgen i : OperatorUnits n))) =
      H.group := by
  rw [H.liftedGenerator_range g hgen]
  exact hgen

/-- FULL binary span follows from the sole ambient operator-generation premise. -/
theorem ambient_generator_label_span {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Submodule.span F2 (Set.range (fun i => H.label (H.liftedGenerator g hgen i))) =
      H.binaryCode.stabilizer :=
  H.generator_label_span (H.liftedGenerator g hgen) (H.liftedGenerator_generates g hgen)

/-- All distinct labels are retained, with no finite-index or independent-basis input. -/
def ambientPresentation {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) : GeneratingPresentation H.binaryCode :=
  H.presentation (H.liftedGenerator g hgen) (H.liftedGenerator_generates g hgen)

theorem ambientPresentation_range {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Set.range (H.ambientPresentation g hgen).generator =
      Set.range (fun i => H.label (H.liftedGenerator g hgen i)) :=
  H.presentation_range (H.liftedGenerator g hgen) (H.liftedGenerator_generates g hgen)

/-- Lifting changes neither occurrence nor any edge of its actual operator graph. -/
theorem liftedGenerator_graph {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    physicalOperatorGraph (fun i => (H.liftedGenerator g hgen i : OperatorUnits n)) =
      physicalOperatorGraph g := rfl

/-- Equality of the ENTIRE original ambient operator clique graph, in both directions. -/
theorem ambientPresentation_graph {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    (H.ambientPresentation g hgen).graph = physicalOperatorGraph g :=
  (H.presentation_graph (H.liftedGenerator g hgen) (H.liftedGenerator_generates g hgen)).trans
    (H.liftedGenerator_graph g hgen)

/-- The end-user theorem directly quantifies arbitrary AMBIENT operator families.
Only the exact physical localized proposition's geometry/scale hypotheses remain. -/
theorem ambient_localized_parameter_bound {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group)
    (hconn : (physicalOperatorGraph g).Connected)
    (hk : 0 < H.binaryCode.encodedQubits) (R : ℕ)
    (hd1 : 1 < H.physicalLogicalDistance hk) (hR : 6 ≤ R)
    (beta cb Cb Cs : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t:ℝ)^beta ≤ ((LocalizedBound.ball (physicalOperatorGraph g) q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((LocalizedBound.ball (physicalOperatorGraph g) q t).card : ℝ) ≤ Cb*(t:ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((LocalizedBound.sphere (physicalOperatorGraph g) q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hsmall : Cs*(2*(R:ℝ))^(beta-1) < (H.physicalLogicalDistance hk : ℝ)) :
    Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) =
        2 ^ H.binaryCode.encodedQubits ∧
      (H.binaryCode.encodedQubits : ℝ) ≤
        3*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*
          ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)*(n:ℝ)/(R:ℝ)^2 := by
  simpa only [H.liftedGenerator_coe] using
    H.localized_parameter_bound (H.liftedGenerator g hgen) (H.liftedGenerator_generates g hgen)
      (by simpa only [H.liftedGenerator_coe] using hconn)
      hk R hd1 hR beta cb Cb Cs hbeta hcb hCb hCs
      (by simpa only [H.liftedGenerator_coe] using hlower)
      (by simpa only [H.liftedGenerator_coe] using hupper)
      (by simpa only [H.liftedGenerator_coe] using hsphere) hsmall

end
end GenericStabilizer.PhysicalPauliSubgroup
