import FractionalDimension.ShellsToBalls
import FractionalDimension.LocalizedTradeoff

/-!
# The actual physical-scale application from sphere hypotheses only

This is manuscript lines 957--997 as a single kernel theorem. The ball bounds
are derived with the printed constants by ShellsToBalls; none are assumptions
of the application. All radii are checked against the actual L/4 shell range.
-/

namespace FractionalDimension.PhysicalScaleApplication

open FractionalDimension.LocalizedBound

/-- The printed eta bound implies the coefficient form used by the floor lemma. -/
theorem eta_mul_distance_constant_le (eta Cd a : ℝ) (hCd : 0 < Cd)
    (hetaUpper : eta ≤ 1/(48*Cd^(1/a))) :
    eta*Cd^(1/a) ≤ 1/48 := by
  have hpow : 0 < Cd^(1/a) := Real.rpow_pos_of_pos hCd _
  have hmul := (le_div_iff₀ (show (0 : ℝ) < 48*Cd^(1/a) by positivity)).mp hetaUpper
  nlinarith

/-- The complete real floor estimate also verifies the exact integer radius
range needed to sum the source's proved spheres. -/
theorem physical_floor_range (eta Cd beta : ℝ) (d L : ℕ)
    (heta : 0 ≤ eta) (hCd : 0 < Cd) (hbeta : 1 < beta)
    (hdUpper : (d:ℝ) ≤ Cd*(L:ℝ)^(beta-1))
    (hetaUpper : eta ≤ 1/(48*Cd^(1/(beta-1)))) :
    6*⌊eta*(d:ℝ)^(1/(beta-1))⌋₊ ≤ L/4 := by
  let R : ℕ := ⌊eta*(d:ℝ)^(1/(beta-1))⌋₊
  have hsix := floor_scale_six_le eta d (beta-1) Cd L
    heta (by linarith) hCd.le (Nat.cast_nonneg L) (Nat.cast_nonneg d)
    hdUpper (eta_mul_distance_constant_le eta Cd (beta-1) hCd hetaUpper)
  have hreal : ((48*R : ℕ) : ℝ) ≤ (L:ℝ) := by
    dsimp [R]
    push_cast
    nlinarith
  have hnat : 48*R ≤ L := by exact_mod_cast hreal
  change 6*R ≤ L/4
  omega

/-- The exact factor-twelve physical-scale bound for the same actual code and
presentation, using only source-range sphere assumptions. The coefficient M
is the manuscript's explicit ceil with the exact summed-shell ball constants. -/
theorem physical_scale_parameter_tradeoff {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hconn : P.graph.Connected)
    (d L : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d)
    (beta cs Cs Cd eta : ℝ)
    (hbeta : 1 < beta) (hcs : 0 < cs) (hCs : 0 < Cs)
    (hCd : 0 < Cd) (heta : 0 < eta)
    (hdUpper : (d:ℝ) ≤ Cd*(L:ℝ)^(beta-1))
    (hshellLower : ∀ q s, 1 ≤ s → s ≤ L/4 →
      cs*(s:ℝ)^(beta-1) ≤ ((sphere P.graph q s).card : ℝ))
    (hshellUpper : ∀ q s, 1 ≤ s → s ≤ L/4 →
      ((sphere P.graph q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hetaUpper : eta ≤ 1/(48*Cd^(1/(beta-1))))
    (hetaSmall : Cs*(2*eta)^(beta-1) ≤ 1/2)
    (hscale : 6 ≤ eta*(d:ℝ)^(1/(beta-1))) :
    let cb : ℝ := cs/beta
    let Cb : ℝ := 1+(2:ℝ)^beta*Cs/beta
    let M : ℕ := ⌈(Cb/cb)*(9:ℝ)^beta⌉₊
    (C.encodedQubits : ℝ)*(d:ℝ)^(2/(beta-1)) ≤
      (12*(M:ℝ)*((M:ℝ)-1)/eta^2)*(n:ℝ) := by
  dsimp only
  let R : ℕ := ⌊eta*(d:ℝ)^(1/(beta-1))⌋₊
  obtain ⟨hcb, hCb, hballs⟩ := ShellsToBalls.balls_of_sphere_power_bounds
    P.graph hconn beta cs Cs (L/4) hbeta hcs hCs hshellLower hshellUpper
  have hphysical : 6*R ≤ L/4 :=
    physical_floor_range eta Cd beta d L heta.le hCd hbeta hdUpper hetaUpper
  have hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      (cs/beta)*(t:ℝ)^beta ≤ ((ball P.graph q t).card : ℝ) := by
    intro q t ht htR
    exact (hballs q t ht (htR.trans hphysical)).1
  have hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((ball P.graph q t).card : ℝ) ≤ (1+(2:ℝ)^beta*Cs/beta)*(t:ℝ)^beta := by
    intro q t ht htR
    exact (hballs q t ht (htR.trans hphysical)).2
  have hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((sphere P.graph q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1) := by
    intro q s hs hsR
    exact hshellUpper q s hs (by omega)
  exact localized_parameter_tradeoff P hconn d R hd hd1
    beta (cs/beta) (1+(2:ℝ)^beta*Cs/beta) Cs eta
    hbeta hcb hCb hCs heta hscale rfl hlower hupper hsphere hetaSmall

end FractionalDimension.PhysicalScaleApplication

#print axioms FractionalDimension.PhysicalScaleApplication.physical_floor_range
#print axioms FractionalDimension.PhysicalScaleApplication.physical_scale_parameter_tradeoff