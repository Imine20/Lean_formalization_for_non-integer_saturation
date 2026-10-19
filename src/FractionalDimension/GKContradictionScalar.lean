import FractionalDimension.GKDirectionsBudgets
namespace FractionalDimension.GKDistance
open scoped BigOperators

/-- The two honest spectral bounds give the diagonal exceptional coefficient. -/
theorem contradiction_density_coefficient (rho Delta alpha la lb A : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (ha : 0 < alpha) (hA : 0 ≤ A)
    (hla : la^2 ≤ 4*Delta) (hlb : lb^2 ≤ 4*Delta) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤ 64/(alpha^2*rho^2*Delta^2)*A := by
  have hp : (la*lb)^2 ≤ 16*Delta^2 := by
    have hh := mul_le_mul hla hlb (sq_nonneg lb) (by positivity : 0 ≤ 4*Delta)
    nlinarith [sq_nonneg (la*lb)]
  apply (div_le_iff₀ (by positivity : 0 < (alpha*rho*Delta^2)^2)).mpr
  have he : 64/(alpha^2*rho^2*Delta^2)*A*(alpha*rho*Delta^2)^2 = 64*Delta^2*A := by
    field_simp
    <;> ring
  rw [he]
  nlinarith

/-- Explicit feasible inequalities make both incidence costs small. -/
theorem contradiction_budget_coefficient (rho Delta alpha l la lb A B S : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (ha : 0 < alpha)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAS : A ≤ S) (hBS : B ≤ S)
    (hl : l^2 ≤ 4*Delta) (hla : la^2 ≤ 4*Delta) (hlb : lb^2 ≤ 4*Delta)
    (halpha : 1024*alpha ≤ rho^2) (hdegree : 4096 ≤ alpha^2*rho^2*Delta) :
    alpha*Delta*(4*l^2*A/(rho*Delta/2)^2) +
      Delta*(4*(la*lb)^2*B/(alpha*rho*Delta^2)^2) ≤ 5/64*S := by
  have hs : 0 ≤ S := hA.trans hAS
  have hc := counting_clustering_coefficient rho Delta l A hr hd hA hl
  have he := contradiction_density_coefficient rho Delta alpha la lb B hr hd ha hB hla hlb
  have hc' : alpha*Delta*(64/(rho^2*Delta)*A) ≤ S/16 := by
    have hp : 0 < rho^2*Delta := by positivity
    have hid : alpha*Delta*(64/(rho^2*Delta)*A) = 64*alpha/rho^2*A := by field_simp <;> ring
    rw [hid]
    have hh : 64*alpha/rho^2 ≤ 1/16 := by
      apply (div_le_iff₀ (by positivity : 0 < rho^2)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hA).trans (by linarith)
  have he' : Delta*(64/(alpha^2*rho^2*Delta^2)*B) ≤ S/64 := by
    have hid : Delta*(64/(alpha^2*rho^2*Delta^2)*B) =
        64/(alpha^2*rho^2*Delta)*B := by field_simp <;> ring
    rw [hid]
    have hh : 64/(alpha^2*rho^2*Delta) ≤ 1/64 := by
      apply (div_le_iff₀ (by positivity : 0 < alpha^2*rho^2*Delta)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hB).trans (by linarith)
  have hc'' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ alpha*Delta)
  have he'' := mul_le_mul_of_nonneg_left he hd.le
  linarith

theorem contradiction_exception_coefficient (rho Delta alpha la lb A S : ℝ)
    (hr : 0 < rho) (hd : 1 ≤ Delta) (ha : 0 < alpha)
    (hA : 0 ≤ A) (hAS : A ≤ S)
    (hla : la^2 ≤ 4*Delta) (hlb : lb^2 ≤ 4*Delta)
    (hdegree : 4096 ≤ alpha^2*rho^2*Delta) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤ S/64 := by
  have hd' : 0 < Delta := by linarith
  have he := contradiction_density_coefficient rho Delta alpha la lb A hr hd' ha hA hla hlb
  have hh : 64/(alpha^2*rho^2*Delta^2) ≤ 1/64 := by
    apply (div_le_iff₀ (by positivity : 0 < alpha^2*rho^2*Delta^2)).mpr
    have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ alpha^2*rho^2*Delta)
    nlinarith
  exact he.trans ((mul_le_mul_of_nonneg_right hh hA).trans (by linarith))

section
variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

theorem contradiction_ordinary_rows_le_mask (c r : G → I → J → F2)
    (rho Delta alpha : ℝ) (hd : 0 ≤ Delta) (ha : alpha ≤ rho/2) :
    let E := Finset.univ.filter (fun h => alpha*Delta ≤
      ((nonzeroCols (c h) + nonzeroRows (r h) : ℕ) : ℝ))
    (∑ g, if g ∉ E then nonzeroRows (r g) else 0) ≤
      ∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho*Delta/2 then nonzeroRows (r g) else 0 := by
  classical
  intro E
  apply Finset.sum_le_sum
  intro g _
  by_cases hg : g ∈ E
  · simp [hg]
  · have hc := (counting_nonexceptional_cancellation c r rho Delta alpha hd ha g hg).2
    simp [hg, hc]

/-- Actual finite row/column pigeonhole, followed by the controlled budgets. -/
theorem contradiction_active_budget (z c r : G → I → J → F2)
    (hz : ∀ g, z g = c g + r g) (rho Delta alpha S : ℝ)
    (hd : 0 ≤ Delta) (ha : alpha ≤ rho/2)
    (hc : ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho*Delta/2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤ 5/64*S)
    (hr : ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho*Delta/2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤ 5/64*S)
    (he : ((Finset.univ.filter (fun g => alpha*Delta ≤
      ((nonzeroCols (c g) + nonzeroRows (r g) : ℕ) : ℝ))).card : ℝ) ≤ S/64) :
    ((Finset.univ.filter (fun g => z g ≠ 0)).card : ℝ) ≤ 11/64*S := by
  classical
  let E := Finset.univ.filter (fun g => alpha*Delta ≤
    ((nonzeroCols (c g) + nonzeroRows (r g) : ℕ) : ℝ))
  have hc' := counting_ordinary_columns_le_mask c r rho Delta alpha hd ha
  have hr' := contradiction_ordinary_rows_le_mask c r rho Delta alpha hd ha
  rcases counting_ordinary_line_dichotomy z c r hz E with h | h
  · have hR : ((Finset.univ.filter (fun g => z g ≠ 0)).card : ℝ) ≤
        2*((∑ g, if g ∉ E then nonzeroCols (c g) else 0 : ℕ) : ℝ) + E.card := by exact_mod_cast h
    have hcR : ((∑ g, if g ∉ E then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
        ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho*Delta/2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) := by exact_mod_cast hc'
    change (E.card : ℝ) ≤ S/64 at he
    linarith
  · have hR : ((Finset.univ.filter (fun g => z g ≠ 0)).card : ℝ) ≤
        2*((∑ g, if g ∉ E then nonzeroRows (r g) else 0 : ℕ) : ℝ) + E.card := by exact_mod_cast h
    have hrR : ((∑ g, if g ∉ E then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
        ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho*Delta/2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) := by exact_mod_cast hr'
    change (E.card : ℝ) ≤ S/64 at he
    linarith
end
end FractionalDimension.GKDistance
