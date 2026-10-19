import FractionalDimension.GKSlackScalar
namespace FractionalDimension.GKDistance
/-- Convert the unsquared almost-Ramanujan bound without changing degree. -/
theorem slack_spectral_square (D epsilon l : ℝ) (hD : 0 < D)
    (hl0 : 0 ≤ l) (hl : l ≤ 2*D^(1/2+epsilon)) :
    l^2 ≤ 4*(D^(2*epsilon))*D := by
  have hh := mul_le_mul hl hl hl0 (by positivity : 0 ≤ 2*D^(1/2+epsilon))
  have he : (D^(1/2+epsilon))^2 = D^(2*epsilon)*D := by
    rw [← Real.rpow_mul_natCast hD.le]
    rw [show (1/2+epsilon)*(2:ℕ) = 2*epsilon+1 by push_cast; ring]
    rw [Real.rpow_add hD, Real.rpow_one]
  nlinarith
end FractionalDimension.GKDistance
