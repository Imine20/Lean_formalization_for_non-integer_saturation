import InitialGap.ArithmeticPrincipalCount

namespace InitialGap.ArithmeticPrincipalCount20261016
open Density20261016
noncomputable section

/-- The existing divisor exponent can be chosen half as large as the requested height exponent. -/
theorem quadratic_envelope_rpow (ε R : ℝ) (hε : 0≤ε) (hR : 1≤R) :
    (3*R^2+1)^(ε/2) ≤ (4:ℝ)^(ε/2)*R^ε := by
  have hsq : 1≤R^2 := by nlinarith
  calc
    _ ≤ (4*R^2)^(ε/2) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    _ = (4:ℝ)^(ε/2)*(R^2)^(ε/2) := Real.mul_rpow (by norm_num) (sq_nonneg R)
    _ = (4:ℝ)^(ε/2)*R^ε := by
      rw [← Real.rpow_natCast_mul (by linarith : 0≤R) 2 (ε/2)]
      congr 2
      ring

/-- A uniform count of DISTINCT nonidentity matrices in the actual principal congruence box.
The parabolic term R/N is retained, and constants precede both level and height. -/
theorem nonidentityBox_uniform_power_count (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ N R : ℤ, 3≤N → 1≤R →
      ((nonidentityBox N R).card:ℝ) ≤
        K*(R:ℝ)^ε*((R:ℝ)^2/(N:ℝ)^3+(R:ℝ)/(N:ℝ)) := by
  obtain ⟨C,hC,hcount⟩ := InitialGap.AnalyticDensity20261016.matrixBox_power_bound (ε/2) (by positivity)
  let K : ℝ := 8+32*C*(4:ℝ)^(ε/2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro N R hN hR
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hRr : 1≤(R:ℝ) := by exact_mod_cast hR
  by_cases hsmall : R<N
  · rw [nonidentityBox_card_zero_of_small hN hsmall]
    norm_num only [Nat.cast_zero]
    dsimp [K]
    positivity
  have horder : (N:ℝ)≤(R:ℝ) := by exact_mod_cast (show N≤R by omega)
  let X : ℝ := (R:ℝ)/(N:ℝ)
  let Y : ℝ := (R:ℝ)/(N:ℝ)^2
  let A : ℝ := (4:ℝ)^(ε/2)
  let P : ℝ := (R:ℝ)^ε
  have hX : 1≤X := (one_le_div hNr).mpr horder
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hP : 1≤P := Real.one_le_rpow hRr hε.le
  have hA : 0<A := by dsimp [A]; positivity
  have hoff : ((R/N+1-(-R)/N).toNat:ℝ)≤4*X :=
    (off_window_bound N R (by omega) (by omega)).trans (by calc _=2*X+2 := by dsimp [X]; ring
                                                                        _≤4*X := by linarith)
  have hdiag : (((R-1)/N+1-(-R-1)/N).toNat:ℝ)≤4*X :=
    (diagonal_window_bound N R (by omega) (by omega)).trans (by calc _=2*X+2 := by dsimp [X]; ring
                                                                        _≤4*X := by linarith)
  have htrace : (((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat:ℝ)≤4*(Y+1) :=
    (trace_window_bound N R (by omega) (by omega)).trans (by calc _=4*Y+2 := by dsimp [Y]; ring
                                                                        _≤4*(Y+1) := by linarith)
  have hpow : (((3*R^2+1:ℤ):ℝ))^(ε/2)≤A*P := by
    convert quadratic_envelope_rpow ε (R:ℝ) hε.le hRr using 1
    push_cast
    rfl
  have hraw := hcount N R hN (by omega)
  have hbox : ((matrixBox N R).card:ℝ)≤8*X+32*C*A*P*(Y+1)*X := by
    calc
      _ ≤ 2*((R/N+1-(-R)/N).toNat:ℝ) +
        (((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat:ℝ) *
        (((R-1)/N+1-(-R-1)/N).toNat:ℝ) *
        (2*C*(((3*R^2+1:ℤ):ℝ))^(ε/2)) := hraw
      _ ≤ 2*(4*X)+(4*(Y+1))*(4*X)*(2*C*(A*P)) := by
        gcongr
      _ = 8*X+32*C*A*P*(Y+1)*X := by ring
  have herase : ((nonidentityBox N R).card:ℝ)≤((matrixBox N R).card:ℝ) := by
    exact_mod_cast (Finset.card_erase_le (s:=matrixBox N R) (a:=(1,0,0,1)))
  have hsum : 0≤X*Y+X := by positivity
  have habsorb : 8*X≤8*P*(X*Y+X) := by
    calc
      _ ≤ 8*(X*Y+X) := by nlinarith
      _ ≤ 8*P*(X*Y+X) := by nlinarith
  calc
    _ ≤ 8*X+32*C*A*P*(Y+1)*X := herase.trans hbox
    _ ≤ K*P*(X*Y+X) := by dsimp [K]; nlinarith [habsorb]
    _ = K*(R:ℝ)^ε*((R:ℝ)^2/(N:ℝ)^3+(R:ℝ)/(N:ℝ)) := by
      dsimp [P,X,Y]
      field_simp

end
end InitialGap.ArithmeticPrincipalCount20261016
