import FractionalDimension.OperatorMinimum
import FractionalDimension.LocalizedTradeoff
import FractionalDimension.PhysicalScaleApplication

set_option backward.isDefEq.respectTransparency false

/-! Localized parameter theorems over ALL actual operator lists generating the
fixed CSS stabilizer group. Arbitrary index universes, infinite repetition,
high weight and nonlocal support remain admissible. The graph is the actual
commutation-probe operator graph. No supplied coordinates/locality are used. -/
namespace CSSHilbert.OperatorLocalized
open FractionalDimension
open FractionalDimension.LocalizedBound
noncomputable section
universe u

/-- Full finite Pauli VALUE range, retaining the exact operator support graph. -/
def finitePresentation {M : CSSMatrixFamily} (Q : OperatorPresentationFamily.{u} M) :
    PresentationFamily M.toStabilizerFamily :=
  Q.toPhysical.toIndexed.toPresentationFamily

theorem finitePresentation_graphs {M : CSSMatrixFamily} (Q : OperatorPresentationFamily.{u} M) :
    presentationGraphs (finitePresentation Q) = Q.graphs := by
  calc
    presentationGraphs (finitePresentation Q) = Q.toPhysical.toIndexed.graphs :=
      IndexedPresentationFamily.compressed_graphs_eq _
    _ = Q.toPhysical.graphs := PhysicalPresentationFamily.toIndexed_graphs_eq _
    _ = Q.graphs := OperatorPresentationFamily.toPhysical_graphs_eq _

/-- The complete factor-three integer-radius proposition, for arbitrary actual
operator generating lists. There is no degree/weight/regularity restriction. -/
theorem localized_bound_actual_operators {M : CSSMatrixFamily}
    (Q : OperatorPresentationFamily.{u} M) (m d R : ℕ)
    (hd : (M.toStabilizerFamily.code m).DistanceAtLeast d) (hd1 : 1 < d) (hR : 6 ≤ R)
    (beta cb Cb Cs : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t : ℝ)^beta ≤ ((ball (Q.graphs m) q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((ball (Q.graphs m) q t).card : ℝ) ≤ Cb*(t : ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((sphere (Q.graphs m) q s).card : ℝ) ≤ Cs*(s : ℝ)^(beta-1))
    (hsmall : Cs*(2*(R : ℝ))^(beta-1) < (d : ℝ)) :
    ((M.toStabilizerFamily.code m).encodedQubits : ℝ) ≤
      3*(⌈(Cb/cb)*(9 : ℝ)^beta⌉₊ : ℝ)*
        ((⌈(Cb/cb)*(9 : ℝ)^beta⌉₊ : ℝ)-1)*(M.n m : ℝ)/(R : ℝ)^2 := by
  let F := finitePresentation Q
  have hg : (F m).presentation.graph = Q.graphs m :=
    congrFun (finitePresentation_graphs Q) m
  exact LocalizedBound.localized_parameter_bound (F m).presentation (F m).connected
    d R hd hd1 hR beta cb Cb Cs hbeta hcb hCb hCs
    (by simpa only [hg, CSSMatrixFamily.toStabilizerFamily] using hlower) (by simpa only [hg, CSSMatrixFamily.toStabilizerFamily] using hupper)
    (by simpa only [hg, CSSMatrixFamily.toStabilizerFamily] using hsphere) hsmall

/-- The exact factor-twelve physical-scale theorem also covers all actual
operator lists, with no coordinate decomposition or locality certificate. -/
theorem physical_tradeoff_actual_operators {M : CSSMatrixFamily}
    (Q : OperatorPresentationFamily.{u} M) (m d L : ℕ)
    (hd : (M.toStabilizerFamily.code m).DistanceAtLeast d) (hd1 : 1 < d)
    (beta cs Cs Cd eta : ℝ) (hbeta : 1 < beta)
    (hcs : 0 < cs) (hCs : 0 < Cs) (hCd : 0 < Cd) (heta : 0 < eta)
    (hdUpper : (d : ℝ) ≤ Cd*(L : ℝ)^(beta-1))
    (hshellLower : ∀ q s, 1 ≤ s → s ≤ L/4 →
      cs*(s : ℝ)^(beta-1) ≤ ((sphere (Q.graphs m) q s).card : ℝ))
    (hshellUpper : ∀ q s, 1 ≤ s → s ≤ L/4 →
      ((sphere (Q.graphs m) q s).card : ℝ) ≤ Cs*(s : ℝ)^(beta-1))
    (hetaUpper : eta ≤ 1/(48*Cd^(1/(beta-1))))
    (hetaSmall : Cs*(2*eta)^(beta-1) ≤ 1/2)
    (hscale : 6 ≤ eta*(d : ℝ)^(1/(beta-1))) :
    let cb : ℝ := cs/beta
    let Cb : ℝ := 1+(2 : ℝ)^beta*Cs/beta
    let K : ℕ := ⌈(Cb/cb)*(9 : ℝ)^beta⌉₊
    ((M.toStabilizerFamily.code m).encodedQubits : ℝ)*(d : ℝ)^(2/(beta-1)) ≤
      (12*(K : ℝ)*((K : ℝ)-1)/eta^2)*(M.n m : ℝ) := by
  let F := finitePresentation Q
  have hg : (F m).presentation.graph = Q.graphs m :=
    congrFun (finitePresentation_graphs Q) m
  exact PhysicalScaleApplication.physical_scale_parameter_tradeoff (F m).presentation (F m).connected
    d L hd hd1 beta cs Cs Cd eta hbeta hcs hCs hCd heta hdUpper
    (by simpa only [hg, CSSMatrixFamily.toStabilizerFamily] using hshellLower) (by simpa only [hg, CSSMatrixFamily.toStabilizerFamily] using hshellUpper)
    hetaUpper hetaSmall hscale

end
end CSSHilbert.OperatorLocalized
#print axioms CSSHilbert.OperatorLocalized.finitePresentation_graphs
#print axioms CSSHilbert.OperatorLocalized.localized_bound_actual_operators
#print axioms CSSHilbert.OperatorLocalized.physical_tradeoff_actual_operators
