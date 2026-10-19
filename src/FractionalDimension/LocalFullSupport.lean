import FractionalDimension.GKTensor
import FractionalDimension.SupportMinimal

namespace FractionalDimension.LocalCodes
open scoped BigOperators
open GKDistance

def FullSupport {I : Type*} (C : Submodule F2 (I→F2)) : Prop :=
  ∀ i, ∃ w∈C, w i≠0

/-- A weight-one dual word is the exact obstruction to full coordinate support. -/
theorem fullSupport_of_dual_distance {I : Type*} [Fintype I]
    (C : Submodule F2 (I→F2)) {d : ℝ} (hd : 1<d)
    (hdual : ∀ w∈binaryDual C, w≠0 → d≤(weight w:ℝ)) : FullSupport C := by
  classical
  intro i
  by_contra hnone
  push_neg at hnone
  let e : I→F2 := Pi.single i 1
  have hem : e∈binaryDual C := by
    intro w hw
    simpa [e,Pi.single_apply,mul_ite] using hnone w hw
  have hne : e≠0 := by
    intro hz
    have h := congrFun hz i
    norm_num [e] at h
  have hew : weight e=1 := by
    unfold weight
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext k
    simp [e,Pi.single_apply]
  have hbound := hdual e hem hne
  rw [hew] at hbound
  norm_num at hbound
  linarith

/-- Full support is inherited by any spanning named row family, including a
support-minimal basis and arbitrary redundant rows. -/
theorem exists_row_nonzero_of_span {I K : Type*}
    (C : Submodule F2 (I→F2)) (g : K→I→F2)
    (hspan : Submodule.span F2 (Set.range g)=C) (hfull : FullSupport C) (i : I) :
    ∃ k, g k i≠0 := by
  obtain ⟨w,hw,hwi⟩ := hfull i
  by_contra hnone
  push_neg at hnone
  have hzero : ∀ x∈Submodule.span F2 (Set.range g), x i=0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k,rfl⟩ := hx; exact hnone k
    | zero => rfl
    | add x y hx hy ihx ihy => simp [ihx,ihy]
    | smul a x hx ih => simp [ih]
  exact hwi (hzero w (hspan.symm ▸ hw))

/-- Simultaneous primal and dual product expansion gives full support in all
four actual local codes once the honest local distance exceeds one. -/
theorem fullSupport_four_of_productExpansion {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (CA : Submodule F2 (I→F2)) (CB : Submodule F2 (J→F2))
    {rho Delta : ℝ} (hd : 1<rho*Delta)
    (hp : ProductExpansion CA CB rho Delta)
    (hq : ProductExpansion (binaryDual CA) (binaryDual CB) rho Delta) :
    FullSupport CA ∧ FullSupport CB ∧ FullSupport (binaryDual CA) ∧ FullSupport (binaryDual CB) := by
  have hnonneg : 0≤rho*Delta := by linarith
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨fullSupport_of_dual_distance CA hd (fun w hw hne =>
    factorA_distance hq hnonneg j w hw hne),
    fullSupport_of_dual_distance CB hd (fun w hw hne =>
    factorB_distance hq hnonneg i w hw hne),?_,?_⟩
  · apply fullSupport_of_dual_distance (binaryDual CA) hd
    intro w hw hne
    rw [binaryDual_involutive] at hw
    exact factorA_distance hp hnonneg j w hw hne
  · apply fullSupport_of_dual_distance (binaryDual CB) hd
    intro w hw hne
    rw [binaryDual_involutive] at hw
    exact factorB_distance hp hnonneg i w hw hne

end FractionalDimension.LocalCodes