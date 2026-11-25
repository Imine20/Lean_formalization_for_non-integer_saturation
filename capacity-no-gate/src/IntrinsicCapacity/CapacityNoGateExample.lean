import IntrinsicCapacity.CapacityNoGate

/-! A real theorem call on a disconnected two-qubit stabilizer code. -/

namespace FractionalDimension.CapacityNoGate.Example

open CapacityMetric

private def code : BinaryStabilizer 2 where
  stabilizer := ⊥
  isotropic := by
    intro p hp q hq
    have hz : p = 0 := by simpa using hp
    simp [hz, symplectic]

private def checks : GeneratingPresentation code where
  generatorCount := 0
  generator := Fin.elim0
  span_eq := by
    have h : Set.range (Fin.elim0 : Fin 0 → Pauli 2) = ∅ := by
      ext p
      constructor
      · rintro ⟨i, _⟩
        exact i.elim0
      · exact fun h => h.elim
    simp [h, code]

private theorem graph_eq : checks.graph = ⊥ := by
  ext i j
  constructor
  · rintro ⟨_, w, _⟩
    exact w.elim0
  · simp

private theorem hasLogical : code.HasLogical := by
  refine ⟨(fun _ => 1, 0), ?_, ?_⟩
  · intro s hs
    have hz : s = 0 := by simpa [code] using hs
    simp [symplectic, hz]
  · intro hp
    have hzero : ((fun _ : Fin 2 => (1 : F2)), (0 : Fin 2 → F2)) = 0 := by
      simpa [code] using hp
    have h := congrArg (fun p : Pauli 2 => p.1 (0 : Fin 2)) hzero
    exact one_ne_zero h

private theorem ball_eq (v : Fin 2) (r : ℕ) :
    ambientBall checks.graph v r = {v} := by
  ext w
  rw [mem_ambientBall, graph_eq, Finset.mem_singleton]
  by_cases e : v = w
  · subst w
    simp
  · simp [SimpleGraph.edist_bot_of_ne e, Ne.symm e]

private theorem cover :
    UniformComponentCover (fun _ => 2) (fun _ => checks.graph) 0 := by
  refine ⟨1, by norm_num, ?_⟩
  intro m v r R hr _
  refine ⟨{v}, ?_, by simp⟩
  intro w hw
  have hvw : v = w := by
    have hreach := SimpleGraph.edist_ne_top_iff_reachable.mpr hw.1
    by_contra h
    exact hreach (by simpa [graph_eq] using (SimpleGraph.edist_bot_of_ne h))
  subst w
  exact ⟨v, Finset.mem_singleton_self v, ⟨SimpleGraph.Reachable.refl v, by simpa using hr.le⟩⟩

theorem disconnected_example :
    (∃ KI : ℝ, 0 < KI ∧
      (code.encodedQubits : ℝ) * (code.ordinaryDistance hasLogical : ℝ) ^ (2 / ((2 : ℝ) - 1))
        ≤ KI * 2) ∧
    (∃ KII : ℝ, 0 < KII ∧ (code.ordinaryDistance hasLogical : ℝ) ^ ((2 : ℝ) / (2 - 1))
        ≤ KII * 2) := by
  have hupper (m : ℕ) (v : Fin 2) (r : ℕ) (hr : 1 ≤ r) :
      ((ambientBall checks.graph v r).card : ℝ) ≤ (1 : ℝ) * (r : ℝ) ^ (2 : ℝ) := by
    rw [ball_eq, Finset.card_singleton, Nat.cast_one, one_mul]
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact Real.one_le_rpow hr' (by norm_num)
  have h := capacity_no_gate (n := fun _ => 2) (fun _ => code) (fun _ => checks)
    (fun _ => hasLogical) (beta := 2) (Cb := 1) (by norm_num) (by norm_num)
    ⟨0, cover⟩ hupper
  rcases h with ⟨⟨KI, hKI, hI⟩, ⟨KII, hKII, hII⟩⟩
  exact ⟨⟨KI, hKI, hI 0⟩, ⟨KII, hKII, hII 0⟩⟩

#print axioms FractionalDimension.CapacityNoGate.capacity_no_gate
#print axioms disconnected_example

end FractionalDimension.CapacityNoGate.Example
