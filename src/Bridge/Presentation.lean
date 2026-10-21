import Bridge.StabilizerGroup
import Bridge.BinaryModel
namespace CSSHilbert
noncomputable section
open FractionalDimension
open scoped BigOperators
variable {n : ℕ}

/-- Arbitrary mixed generating lists are handled through their complete binary span. -/
theorem closure_mixed {ι : Type*} (CX CZ : Submodule (ZMod 2) (Bits n))
    (h : CX ≤ perp CZ) (g : ι → Bits n × Bits n)
    (hs : Submodule.span (ZMod 2) (Set.range g) = CX.prod CZ) :
    Subgroup.closure (Set.range (fun i => pauliUnit (g i).1 (g i).2)) = actualStabilizer CX CZ h := by
  let G := Subgroup.closure (Set.range (fun i => pauliUnit (g i).1 (g i).2))
  have hrow i : g i ∈ CX.prod CZ := by rw [← hs]; exact Submodule.subset_span ⟨i,rfl⟩
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro u ⟨i,rfl⟩
    exact ⟨(g i).1,(hrow i).1,(g i).2,(hrow i).2,rfl⟩
  · rintro u ⟨a,ha,b,hb,rfl⟩
    have hp : (a,b) ∈ Submodule.span (ZMod 2) (Set.range g) := by rw [hs]; exact ⟨ha,hb⟩
    have hforall : ∀ p ∈ Submodule.span (ZMod 2) (Set.range g),
        pauliUnit p.1 p.2 ∈ G := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp => obtain ⟨i,rfl⟩ := hp; exact Subgroup.subset_closure ⟨i,rfl⟩
      | zero => simpa using G.one_mem
      | add p q hp hq ihp ihq =>
        have hp' : p ∈ CX.prod CZ := by rw [← hs]; exact hp
        have hq' : q ∈ CX.prod CZ := by rw [← hs]; exact hq
        change pauliUnit (p.1 + q.1) (p.2 + q.2) ∈ G
        simpa only [pauliUnit_mul p.1 p.2 q.1 q.2 (h hq'.1 p.2 hp'.2)] using G.mul_mem ihp ihq
      | smul c p hp ih =>
        fin_cases c
        · change pauliUnit ((0 : ZMod 2) • p.1) ((0 : ZMod 2) • p.2) ∈ G
          simpa only [zero_smul, pauliUnit_zero] using G.one_mem
        · change pauliUnit ((1 : ZMod 2) • p.1) ((1 : ZMod 2) • p.2) ∈ G
          simpa only [one_smul] using ih
    exact hforall (a,b) hp

theorem X_commutes_P_iff (a b c : Bits n) :
    (X c).comp (P a b) = (P a b).comp (X c) ↔ dot b c = 0 := by
  constructor
  · intro he
    have ht := congrArg (fun T : Module.End ℂ (Hilbert n) =>
      T (WithLp.toLp 2 (fun _ => (1:ℂ))) 0) he
    change sign (dot b (0+c+a))*1 = sign (dot b (0+a))*1 at ht
    simp only [zero_add, mul_one, dot_add_right, sign_add] at ht
    have hs : sign (dot b c) = 1 :=
      mul_right_cancel₀ (sign_ne_zero (dot b a)) (by simpa using ht)
    exact (sign_eq_one _).mp hs
  · intro h
    ext f x
    change sign (dot b (x+c+a))*f (x+c+a) = sign (dot b (x+a))*f (x+a+c)
    rw [show x+c+a = (x+a)+c by abel, dot_add_right, h, add_zero]

theorem Z_commutes_P_iff (a b d : Bits n) :
    (Z d).comp (P a b) = (P a b).comp (Z d) ↔ dot d a = 0 := by
  constructor
  · intro he
    have ht := congrArg (fun T : Module.End ℂ (Hilbert n) =>
      T (WithLp.toLp 2 (fun _ => (1:ℂ))) 0) he
    change sign (dot d 0)*(sign (dot b (0+a))*1) =
      sign (dot b (0+a))*(sign (dot d (0+a))*1) at ht
    simp only [zero_add, dot_zero, sign_zero, one_mul, mul_one] at ht
    have hs : 1 = sign (dot d a) :=
      mul_left_cancel₀ (sign_ne_zero (dot b a)) (by simpa using ht)
    exact (sign_eq_one _).mp hs.symm
  · intro h
    ext f x
    change sign (dot d x)*(sign (dot b (x+a))*f (x+a)) =
      sign (dot b (x+a))*(sign (dot d (x+a))*f (x+a))
    simp only [dot_add_right, h, add_zero]
    ring

/-- Actual site support, detected by commutation with the two one-qubit Pauli probes. -/
def operatorNonidentityAt (T : Module.End ℂ (Hilbert n)) (i : Fin n) : Prop :=
  (X (Pi.single i 1)).comp T ≠ T.comp (X (Pi.single i 1)) ∨
  (Z (Pi.single i 1)).comp T ≠ T.comp (Z (Pi.single i 1))

theorem operator_support_exact (p : Pauli n) (i : Fin n) :
    operatorNonidentityAt (P p.1 p.2) i ↔ nonidentityAt p i := by
  simp only [operatorNonidentityAt, ne_eq, X_commutes_P_iff, Z_commutes_P_iff]
  simp [dot, Pi.single_apply, nonidentityAt, or_comm]

/-- Edges computed from actual operator supports agree with the existing presentation graph. -/
theorem operator_graph_exact {C : BinaryStabilizer n} (pres : GeneratingPresentation C)
    (q r : Fin n) :
    (q ≠ r ∧ ∃ j, operatorNonidentityAt (P (pres.generator j).1 (pres.generator j).2) q ∧
      operatorNonidentityAt (P (pres.generator j).1 (pres.generator j).2) r) ↔
    pres.graph.Adj q r := by
  simp only [operator_support_exact, GeneratingPresentation.graph_adj_iff]
end
end CSSHilbert
