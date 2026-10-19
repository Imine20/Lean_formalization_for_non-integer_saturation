import FractionalDimension.GKContradictionDensity
import FractionalDimension.GKSlackScalar
namespace FractionalDimension.GKDistance
open scoped BigOperators

/-- The two honest spectral bounds give the diagonal exceptional coefficient. -/
theorem slack_density_coefficient (rho Delta K alpha la lb A : ℝ)
    (hK : 1 ≤ K) (hr : 0 < rho) (hd : 0 < Delta) (ha : 0 < alpha) (hA : 0 ≤ A)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤ 64*K^2/(alpha^2*rho^2*Delta^2)*A := by
  have hp : (la*lb)^2 ≤ 16*K^2*Delta^2 := by
    have hh := mul_le_mul hla hlb (sq_nonneg lb) (by positivity : 0 ≤ 4*K*Delta)
    nlinarith [sq_nonneg (la*lb)]
  apply (div_le_iff₀ (by positivity : 0 < (alpha*rho*Delta^2)^2)).mpr
  have he : 64*K^2/(alpha^2*rho^2*Delta^2)*A*(alpha*rho*Delta^2)^2 = 64*K^2*Delta^2*A := by
    field_simp
  rw [he]
  nlinarith

/-- Explicit feasible inequalities make both incidence costs small. -/
theorem slack_budget_coefficient (rho Delta K alpha l la lb A B S : ℝ)
    (hK : 1 ≤ K) (hr : 0 < rho) (hd : 0 < Delta) (ha : 0 < alpha)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAS : A ≤ S) (hBS : B ≤ S)
    (hl : l^2 ≤ 4*K*Delta) (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (halpha : 1024*alpha*K ≤ rho^2) (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta) :
    alpha*Delta*(4*l^2*A/(rho*Delta/2)^2) +
      Delta*(4*(la*lb)^2*B/(alpha*rho*Delta^2)^2) ≤ 5/64*S := by
  have hs : 0 ≤ S := hA.trans hAS
  have hc := SeedSpectralSlack.clustering_coefficient rho Delta K l A hr hd hA hl
  have he := slack_density_coefficient rho Delta K alpha la lb B hK hr hd ha hB hla hlb
  have hc' : alpha*Delta*(64*K/(rho^2*Delta)*A) ≤ S/16 := by
    have hp : 0 < rho^2*Delta := by positivity
    have hid : alpha*Delta*(64*K/(rho^2*Delta)*A) = 64*alpha*K/rho^2*A := by field_simp
    rw [hid]
    have hh : 64*alpha*K/rho^2 ≤ 1/16 := by
      apply (div_le_iff₀ (by positivity : 0 < rho^2)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hA).trans (by linarith)
  have he' : Delta*(64*K^2/(alpha^2*rho^2*Delta^2)*B) ≤ S/64 := by
    have hid : Delta*(64*K^2/(alpha^2*rho^2*Delta^2)*B) =
        64*K^2/(alpha^2*rho^2*Delta)*B := by field_simp
    rw [hid]
    have hh : 64*K^2/(alpha^2*rho^2*Delta) ≤ 1/64 := by
      apply (div_le_iff₀ (by positivity : 0 < alpha^2*rho^2*Delta)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hB).trans (by linarith)
  have hc'' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ alpha*Delta)
  have he'' := mul_le_mul_of_nonneg_left he hd.le
  linarith

theorem slack_exception_coefficient (rho Delta K alpha la lb A S : ℝ)
    (hK : 1 ≤ K) (hr : 0 < rho) (hd : 1 ≤ Delta) (ha : 0 < alpha)
    (hA : 0 ≤ A) (hAS : A ≤ S)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (hdegree : 4096*K^2 ≤ alpha^2*rho^2*Delta) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤ S/64 := by
  have hd' : 0 < Delta := by linarith
  have he := slack_density_coefficient rho Delta K alpha la lb A hK hr hd' ha hA hla hlb
  have hh : 64*K^2/(alpha^2*rho^2*Delta^2) ≤ 1/64 := by
    apply (div_le_iff₀ (by positivity : 0 < alpha^2*rho^2*Delta^2)).mpr
    have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ alpha^2*rho^2*Delta)
    nlinarith
  exact he.trans ((mul_le_mul_of_nonneg_right hh hA).trans (by linarith))

end FractionalDimension.GKDistance
