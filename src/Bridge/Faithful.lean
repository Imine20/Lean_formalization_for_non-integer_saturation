import Bridge.Presentation
namespace CSSHilbert
open FractionalDimension
noncomputable section
variable {n : ℕ}
local instance faithfulDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem P_inner (a b : Bits n) (f g : Hilbert n) :
    inner ℂ (P a b f) (P a b g) = inner ℂ f g := by
  change inner ℂ (X a (Z b f)) (X a (Z b g)) = _
  rw [X_inner, Z_inner]

theorem actualStabilizer_unitary (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ)
    (u : OperatorUnits n) (hu : u ∈ actualStabilizer CX CZ h) (f g : Hilbert n) :
    inner ℂ (u.val f) (u.val g) = inner ℂ f g := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hu
  exact P_inner a b f g

theorem sign_injective : Function.Injective sign := by
  intro s t h
  fin_cases s <;> fin_cases t
  · rfl
  · change sign (0 : ZMod 2) = sign (1 : ZMod 2) at h
    rw [sign_zero, sign_one] at h
    norm_num at h
  · change sign (1 : ZMod 2) = sign (0 : ZMod 2) at h
    rw [sign_one, sign_zero] at h
    norm_num at h
  · rfl

/-- The canonical complex-operator representation is faithful on binary pairs. -/
theorem P_injective (a b c d : Bits n) (h : P a b = P c d) : a=c ∧ b=d := by
  have hac : a=c := by
    by_contra hn
    let f : Hilbert n := WithLp.toLp 2 (fun x => if x=a then (1:ℂ) else 0)
    have he := congrArg (fun T : Module.End ℂ (Hilbert n) => T f 0) h
    change sign (dot b (0+a))*(if 0+a=a then 1 else 0) =
      sign (dot d (0+c))*(if 0+c=a then 1 else 0) at he
    simp only [zero_add, if_pos rfl, if_neg (Ne.symm hn), mul_one, mul_zero] at he
    simp only [ite_true, mul_one] at he
    exact sign_ne_zero _ he
  subst c
  refine ⟨rfl,?_⟩
  have hd : ∀ x, dot b x = dot d x := by
    intro x
    have he := congrArg (fun T : Module.End ℂ (Hilbert n) =>
      T (WithLp.toLp 2 (fun _ => (1:ℂ))) (x-a)) h
    change sign (dot b (x-a+a))*1 = sign (dot d (x-a+a))*1 at he
    simp only [sub_add_cancel, mul_one] at he
    exact sign_injective he
  apply sub_eq_zero.mp
  apply dot_separates
  intro x
  have he : dot (b-d) x = dot b x - dot d x := by simp [dot, sub_mul, Finset.sum_sub_distrib]
  rw [he, hd x, sub_self]
/-- Nonzero global phase has no effect on actual site support. -/
theorem phase_support_invariant (c : ℂ) (hc : c ≠ 0)
    (T : Module.End ℂ (Hilbert n)) (i : Fin n) :
    operatorNonidentityAt (c • T) i ↔ operatorNonidentityAt T i := by
  simp only [operatorNonidentityAt, LinearMap.comp_smul, LinearMap.smul_comp,
    ne_eq, smul_right_inj hc]

/-- Global phases preserve every edge for every generating list. -/
theorem phase_graph_invariant {ι : Type*} (g : ι → Pauli n) (c : ι → ℂ)
    (hc : ∀ j, c j ≠ 0) (q r : Fin n) :
    (q ≠ r ∧ ∃ j, operatorNonidentityAt (c j • P (g j).1 (g j).2) q ∧
      operatorNonidentityAt (c j • P (g j).1 (g j).2) r) ↔
    (q ≠ r ∧ ∃ j, nonidentityAt (g j) q ∧ nonidentityAt (g j) r) := by
  simp only [phase_support_invariant _ (hc _), operator_support_exact]
end
end CSSHilbert
