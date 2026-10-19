import FractionalDimension.GKSlackDualWeight
import FractionalDimension.GKOrdinaryCSS
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

theorem slack_ordinary_logical_weight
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
    (x : Pauli (Fintype.card (Face G I J)))
    (hx : (code a b p q u v r z hA hB).Logical x) :
    alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2) < (pauliWeight x : ℝ) := by
  rcases ordinary_logical_component a b p q u v r z hA hB x hx with ⟨hlog,hw⟩ | ⟨hlog,hw⟩
  · obtain ⟨w,he⟩ := ordinary_faceVector_surjective (G := G) (I := I) (J := J) x.1
    rw [← he] at hlog hw
    have hb := slack_contradiction_pureX_weight a b p q u v r z hA hB CA CB hu hv hr hz
      rho Delta H K alpha la lb C hK halpha hα hcancel hla hlb halphaSmall hdegree w hlog
    exact hb.trans_le (by exact_mod_cast hw)
  · obtain ⟨w,he⟩ := ordinary_faceVector_surjective (G := G) (I := I) (J := J) x.2
    rw [← he] at hlog hw
    have hb := slack_dual_pureZ_weight a b p q u v r z hA hB CA CB hu hv hr hz
      rho Delta H K alpha la lb C hK halpha hα hcancel hla hlb halphaSmall hdegree w hlog
    exact hb.trans_le (by exact_mod_cast hw)

theorem slack_ordinary_distanceAtLeast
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
    : (code a b p q u v r z hA hB).DistanceAtLeast
      ⌈alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2)⌉₊ := by
  intro x hx
  apply Nat.ceil_le.mpr
  exact (slack_ordinary_logical_weight a b p q u v r z hA hB CA CB hu hv hr hz rho Delta H
    K alpha la lb C hK halpha hα hcancel hla hlb halphaSmall hdegree x hx).le
end
end FractionalDimension.GKDistance
