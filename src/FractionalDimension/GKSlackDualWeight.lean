import FractionalDimension.GKSlackLogical
import FractionalDimension.GKDualSeed
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

theorem slack_dual_pureZ_weight
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (halpha : 0 < alpha) (hα : alpha ≤ 1/2) (hcancel : alpha ≤ rho/2)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halphaSmall : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta)
    (w : Face G I J → F2)
    (hw : (code a b p q u v r z hA hB).Logical (0,faceVector w)) :
    alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2) <
      (pauliWeight (0,faceVector w) : ℝ) := by
  have hu' : Submodule.span F2 (Set.range (fun k i => r k (p i))) = dualCode p (binaryDual CA) := by
    rw [dualCode_span, hr]
  have hr' : Submodule.span F2 (Set.range (fun k i => u k (p i))) =
      binaryDual (dualCode p (binaryDual CA)) := by
    rw [dualCode_span, hu, dualCode_dual, binaryDual_involutive]
  have hz' : Submodule.span F2 (Set.range v) = binaryDual (binaryDual CB) := by
    rw [binaryDual_involutive]; exact hv
  have hlog := (dual_logical_iff a b p q C.involutionA u v r z hA hB (0,faceVector w)).mpr hw
  have hface : dualPauli a (0,faceVector w) =
      (faceVector (w ∘ (dualFace a).symm),0) := by
    have hzero : faceVector (0 : Face G I J → F2) = 0 := by
      ext k
      rfl
    have hcomp : (0 : Face G I J → F2) ∘ (dualFace a).symm = 0 := by
      funext f
      rfl
    have hh := dualPauli_face a (0 : Face G I J → F2) w
    simpa only [hzero, hcomp] using hh
  rw [hface] at hlog
  have hb := slack_contradiction_pureX_weight (fun i => (a i)⁻¹) b p q
    (fun k i => r k (p i)) z (fun k i => u k (p i)) v
    (dualOrthA p u r hA) (dualOrthB v z hB)
    (dualCode p (binaryDual CA)) (binaryDual CB) hu' hz hr' hz'
    rho Delta (dualLocal p CA CB rho Delta H) K alpha la lb
    (dualSpectral a b p q Delta la lb C) hK halpha hα hcancel hla hlb halphaSmall hdegree
    (w ∘ (dualFace a).symm) hlog
  rw [← hface,dualPauli_weight] at hb
  exact hb
end
end FractionalDimension.GKDistance
