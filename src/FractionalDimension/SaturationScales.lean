import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Exact scalar saturation from the six parameter bounds

These are the analytic consequences in manuscript lines 1003--1009 and
1088--1090. Only genuine separate scale bounds for n, k, d are premises.
No rate-distance tradeoff, saturation bound, or concrete-family certificate
is assumed or constructed by this module.
-/

open Filter

namespace FractionalDimension.SaturationScales

/-- The distance power contributes exactly two powers of physical length. -/
theorem distance_scale_power (beta L : ℝ) (hbeta : 1 < beta) (hL : 0 < L) :
    (L^(beta-1))^(2/(beta-1)) = L^(2:ℝ) := by
  rw [← Real.rpow_mul hL.le]
  congr 1
  have hne : beta-1 ≠ 0 := by linarith
  field_simp

/-- The code-dimension and amplified-distance powers multiply to L^beta. -/
theorem scale_product_identity (beta L : ℝ) (hbeta : 1 < beta) (hL : 0 < L) :
    L^(beta-2) * (L^(beta-1))^(2/(beta-1)) = L^beta := by
  rw [distance_scale_power beta L hbeta hL, ← Real.rpow_add hL]
  congr 1
  ring

/-- The complete coefficient identity, valid for arbitrary real dimension
coefficient a and nonnegative distance coefficient b. -/
theorem scaled_product_identity (beta L a b : ℝ)
    (hbeta : 1 < beta) (hL : 0 < L) (hb : 0 ≤ b) :
    (a*L^(beta-2)) * (b*L^(beta-1))^(2/(beta-1)) =
      (a*b^(2/(beta-1)))*L^beta := by
  rw [Real.mul_rpow hb (Real.rpow_nonneg hL.le (beta-1))]
  calc
    (a*L^(beta-2)) * (b^(2/(beta-1))*(L^(beta-1))^(2/(beta-1))) =
        (a*b^(2/(beta-1))) * (L^(beta-2)*(L^(beta-1))^(2/(beta-1))) := by ring
    _ = (a*b^(2/(beta-1)))*L^beta := by rw [scale_product_identity beta L hbeta hL]

/-- The six parameter inequalities imply precisely the two saturation
coefficients displayed here. The positivity of n, k, d is derived. -/
theorem saturation_from_six_parameter_bounds
    (beta L n k d an Bn ak Bk ad Bd : ℝ)
    (hbeta : 2 < beta) (hL : 0 < L)
    (han : 0 < an) (hBn : 0 < Bn) (hak : 0 < ak)
    (hBk : 0 < Bk) (had : 0 < ad) (hBd : 0 < Bd)
    (hnLower : an*L^beta ≤ n) (hnUpper : n ≤ Bn*L^beta)
    (hkLower : ak*L^(beta-2) ≤ k) (hkUpper : k ≤ Bk*L^(beta-2))
    (hdLower : ad*L^(beta-1) ≤ d) (hdUpper : d ≤ Bd*L^(beta-1)) :
    (ak*ad^(2/(beta-1))/Bn)*n ≤ k*d^(2/(beta-1)) ∧
      k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1))/an)*n := by
  have hb1 : 1 < beta := by linarith
  have hp : 0 < 2/(beta-1) := div_pos (by norm_num) (by linarith)
  have hkpos : 0 < k := (show 0 < ak*L^(beta-2) by positivity).trans_le hkLower
  have hdpos : 0 < d := (show 0 < ad*L^(beta-1) by positivity).trans_le hdLower
  have hdlow : (ad*L^(beta-1))^(2/(beta-1)) ≤ d^(2/(beta-1)) :=
    Real.rpow_le_rpow (by positivity) hdLower hp.le
  have hdup : d^(2/(beta-1)) ≤ (Bd*L^(beta-1))^(2/(beta-1)) :=
    Real.rpow_le_rpow hdpos.le hdUpper hp.le
  have hprodLower : (ak*ad^(2/(beta-1)))*L^beta ≤ k*d^(2/(beta-1)) := by
    rw [← scaled_product_identity beta L ak ad hb1 hL had.le]
    exact mul_le_mul hkLower hdlow (by positivity) hkpos.le
  have hprodUpper : k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1)))*L^beta := by
    rw [← scaled_product_identity beta L Bk Bd hb1 hL hBd.le]
    exact mul_le_mul hkUpper hdup (Real.rpow_nonneg hdpos.le _) (by positivity)
  constructor
  · calc
      (ak*ad^(2/(beta-1))/Bn)*n ≤
          (ak*ad^(2/(beta-1))/Bn)*(Bn*L^beta) :=
        mul_le_mul_of_nonneg_left hnUpper (by positivity)
      _ = (ak*ad^(2/(beta-1)))*L^beta := by field_simp
      _ ≤ k*d^(2/(beta-1)) := hprodLower
  · calc
      k*d^(2/(beta-1)) ≤ (Bk*Bd^(2/(beta-1)))*L^beta := hprodUpper
      _ = (Bk*Bd^(2/(beta-1))/an)*(an*L^beta) := by field_simp
      _ ≤ (Bk*Bd^(2/(beta-1))/an)*n :=
        mul_le_mul_of_nonneg_left hnLower (by positivity)

/-- Uniform eventual scale bounds give positive uniform eventual saturation
constants. This is the precise sequence-level content of the Theta statement. -/
theorem eventual_saturation_from_parameter_bounds
    (beta : ℝ) (L n k d : ℕ → ℝ) (an Bn ak Bk ad Bd : ℝ)
    (hbeta : 2 < beta)
    (han : 0 < an) (hBn : 0 < Bn) (hak : 0 < ak)
    (hBk : 0 < Bk) (had : 0 < ad) (hBd : 0 < Bd)
    (hL : ∀ᶠ m in atTop, 0 < L m)
    (hnLower : ∀ᶠ m in atTop, an*(L m)^beta ≤ n m)
    (hnUpper : ∀ᶠ m in atTop, n m ≤ Bn*(L m)^beta)
    (hkLower : ∀ᶠ m in atTop, ak*(L m)^(beta-2) ≤ k m)
    (hkUpper : ∀ᶠ m in atTop, k m ≤ Bk*(L m)^(beta-2))
    (hdLower : ∀ᶠ m in atTop, ad*(L m)^(beta-1) ≤ d m)
    (hdUpper : ∀ᶠ m in atTop, d m ≤ Bd*(L m)^(beta-1)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ᶠ m in atTop, A*n m ≤ k m*(d m)^(2/(beta-1)) ∧
        k m*(d m)^(2/(beta-1)) ≤ B*n m := by
  refine ⟨ak*ad^(2/(beta-1))/Bn, Bk*Bd^(2/(beta-1))/an,
    by positivity, by positivity, ?_⟩
  filter_upwards [hL, hnLower, hnUpper, hkLower, hkUpper, hdLower, hdUpper]
    with m hmL hmnLower hmnUpper hmkLower hmkUpper hmdLower hmdUpper
  exact saturation_from_six_parameter_bounds beta (L m) (n m) (k m) (d m)
    an Bn ak Bk ad Bd hbeta hmL han hBn hak hBk had hBd
    hmnLower hmnUpper hmkLower hmkUpper hmdLower hmdUpper

end FractionalDimension.SaturationScales

#print axioms FractionalDimension.SaturationScales.scale_product_identity
#print axioms FractionalDimension.SaturationScales.saturation_from_six_parameter_bounds
#print axioms FractionalDimension.SaturationScales.eventual_saturation_from_parameter_bounds