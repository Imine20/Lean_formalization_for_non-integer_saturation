import FractionalDimension.LocalizedParameter
import FractionalDimension.LocalizedScale

namespace FractionalDimension.LocalizedBound

/-- The exact factor twelve in the manuscript's physical-scale tradeoff follows
from the complete localized proposition and the actual floor radius. -/
theorem localized_parameter_tradeoff {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hconn : P.graph.Connected)
    (d R : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d)
    (beta cb Cb Cs eta : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs) (heta : 0 < eta)
    (hscale : 6 ≤ eta*(d:ℝ)^(1/(beta-1)))
    (hRdef : R = ⌊eta*(d:ℝ)^(1/(beta-1))⌋₊)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t:ℝ)^beta ≤ ((ball P.graph q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((ball P.graph q t).card : ℝ) ≤ Cb*(t:ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((sphere P.graph q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hetaSmall : Cs*(2*eta)^(beta-1) ≤ 1/2) :
    (C.encodedQubits : ℝ)*(d:ℝ)^(2/(beta-1)) ≤
      (12*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*
        ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)/eta^2)*(n:ℝ) := by
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hR : 6 ≤ R := by
    rw [hRdef]
    exact floor_scale_at_least_six eta d (beta-1) hscale
  have hsmall : Cs*(2*(R:ℝ))^(beta-1) < (d:ℝ) := by
    have hh := floor_scale_sphere_small eta d (beta-1) Cs
      heta.le hdpos (by linarith) hCs.le hetaSmall
    rw [← hRdef] at hh
    linarith
  have hbound := localized_parameter_bound P hconn d R hd hd1 hR
    beta cb Cb Cs hbeta hcb hCb hCs hlower hupper hsphere hsmall
  have hfloor := (floor_scale_bounds eta d (beta-1) (by linarith [hscale])).1
  rw [← hRdef] at hfloor
  have hresult := tradeoff_of_scale_bound C.encodedQubits n d eta (beta-1)
    (3*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1))
    R (Nat.cast_nonneg _) hdpos heta (by omega) hfloor hbound
  convert hresult using 1; ring

end FractionalDimension.LocalizedBound