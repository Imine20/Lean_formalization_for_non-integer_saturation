import FractionalDimension.BGKLRecursion
import FractionalDimension.ScalarBudgets

/-!
# Degree-independent distance from hereditary separators

All stabilizer, correctability, cleaning, union, expansion, recursion, and
scalar-budget arguments used here are proved in the imported project modules.
This theorem discharges BGKLDistanceInput rather than assuming it.
-/

namespace FractionalDimension

/-- A finite-block distance ceiling, valid for every positive separator exponent,
for the actual graph of any finite complete stabilizer generating list. -/
theorem distance_le_geometric_separator_bound
    {N : ℕ} (C : BinaryStabilizer N) (P : GeneratingPresentation C)
    (d : ℕ) (hd : C.DistanceAtLeast d) (hlogical : C.HasLogical)
    (B c : ℝ) (hB : 0 < B) (hc : 0 < c)
    (hsep : ∀ U : Finset (Fin N),
      ∃ S : BalancedSeparator P.graph U, (S.cut.card : ℝ) ≤ B * (U.card : ℝ) ^ c) :
    (d : ℝ) ≤ geometricCoefficient B c * (N : ℝ) ^ c :=
  distance_le_separator_budget C P d hd hlogical B (geometricCoefficient B c) c
    (geometricCoefficient_pos hB hc)
    (coefficient_le_geometricCoefficient hB.le hc)
    (fun _ _ hu hv hcontract => separator_child_budget hB hc hu hv hcontract) hsep

/-- The complete formerly external BGKL distance interface, with no extra input. -/
theorem bgklDistanceInput_proved : BGKLDistanceInput := by
  intro n C d P c hlogical hd hc _hcOne hsep
  obtain ⟨B, hB, hsep⟩ := hsep
  refine ⟨geometricCoefficient B c, geometricCoefficient_pos hB hc, ?_⟩
  intro m
  exact distance_le_geometric_separator_bound (C m) (P m) (d m) (hd m)
    (hlogical m) B c hB hc (hsep m)

end FractionalDimension
