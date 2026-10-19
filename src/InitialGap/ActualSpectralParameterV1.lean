import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace InitialGap.WeakPretraceLimit20261016

/-- The original nonnegative low-energy parameter has a closed-interval spherical
parameter. In particular lambda=0 is retained as s=1, rather than excluded. -/
theorem original_low_energy_parameter {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1/8) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*(1-s) = lam := by
  have hd : 0 ≤ 1-4*lam := by linarith
  have hq := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (1-4*lam)
  refine ⟨(1+Real.sqrt (1-4*lam))/2, ?_, ?_, ?_⟩
  · linarith
  · have : Real.sqrt (1-4*lam) ≤ 1 := by nlinarith
    linarith
  · nlinarith

end InitialGap.WeakPretraceLimit20261016
