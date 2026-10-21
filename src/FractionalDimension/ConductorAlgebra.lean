import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace FractionalDimension.ConductorAlgebra
open Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]
abbrev M₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Coordinates on the actual traceless matrix module. -/
def traceless (a b c : R) : M₂ R := !![a, b; c, -a]

theorem det_traceless (a b c : R) :
    (traceless a b c).det = -a^2 - b*c := by
  simp [traceless, Matrix.det_fin_two]; ring

/-- The sign is plus det(A), equivalently minus a²+bc. -/
theorem det_scalar_add (s t a b c : R) :
    (s • (1 : M₂ R) + t • traceless a b c).det =
      s^2 + (traceless a b c).det * t^2 := by
  simp [traceless, Matrix.det_fin_two]; ring

theorem trace_pairing (a b c x y z : R) :
    ((traceless a b c * traceless x y z) 0 0 +
      (traceless a b c * traceless x y z) 1 1) = 2*a*x + b*z + c*y := by
  simp [traceless, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Perfection in coordinates needs only cancellation of two. -/
theorem trace_pairing_nondegenerate (h2 : IsUnit (2 : R)) (a b c : R)
    (h : ∀ x y z : R, 2*a*x + b*z + c*y = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := h 1 0 0
  have hb := h 0 0 1
  have hc := h 0 1 0
  simp only [mul_one, mul_zero, add_zero, zero_add] at ha hb hc
  exact ⟨h2.mul_left_cancel (by simpa using ha), hb, hc⟩

/-- Every matrix commuting with A is sI+tA if its upper off-diagonal is a unit. -/
theorem centralizer_of_unit_upper (a b c : R) (hb : IsUnit b) (B : M₂ R)
    (h : B * traceless a b c = traceless a b c * B) :
    ∃ s t : R, B = s • (1 : M₂ R) + t • traceless a b c := by
  obtain ⟨u, hu⟩ := hb
  have hb : IsUnit b := hu ▸ u.isUnit
  let t := (↑u⁻¹ : R) * B 0 1
  let s := B 0 0 - t*a
  refine ⟨s, t, ?_⟩
  have h00 := congrArg (fun C : M₂ R => C 0 0) h
  have h01 := congrArg (fun C : M₂ R => C 0 1) h
  simp [traceless, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have ht : t*b = B 0 1 := by
    dsimp [t]; rw [← hu]; simp [mul_left_comm, mul_comm]
  have hc : B 1 0 = t*c := by
    apply hb.mul_left_cancel
    linear_combination -h00 - c*ht
  have hd : B 1 1 = s - t*a := by
    apply hb.mul_left_cancel
    dsimp [s]
    linear_combination -h01 + 2*a*ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceless, s, hc, hd, ht] <;> ring

/-- The other off-diagonal chart, obtained by transposition. -/
theorem centralizer_of_unit_lower (a b c : R) (hc : IsUnit c) (B : M₂ R)
    (h : B * traceless a b c = traceless a b c * B) :
    ∃ s t : R, B = s • (1 : M₂ R) + t • traceless a b c := by
  have htr (x y z : R) : (traceless x y z).transpose = traceless x z y := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hh : B.transpose * traceless a c b = traceless a c b * B.transpose := by
    have ht := congrArg Matrix.transpose h.symm
    simpa only [Matrix.transpose_mul, htr] using ht
  obtain ⟨s,t,he⟩ := centralizer_of_unit_upper a c b hc B.transpose hh
  refine ⟨s,t,?_⟩
  have ht := congrArg Matrix.transpose he
  simpa only [Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, htr] using ht

/-- The diagonal chart uses the invertibility of twice the diagonal entry. -/
theorem centralizer_of_unit_diagonal (a b c : R) (ha : IsUnit (2*a)) (B : M₂ R)
    (h : B * traceless a b c = traceless a b c * B) :
    ∃ s t : R, B = s • (1 : M₂ R) + t • traceless a b c := by
  obtain ⟨u,hu⟩ := ha
  have ha : IsUnit (2*a) := hu ▸ u.isUnit
  let t := (↑u⁻¹ : R) * (B 0 0 - B 1 1)
  let s := B 0 0 - t*a
  have ht : t*(2*a) = B 0 0 - B 1 1 := by
    dsimp [t]; rw [← hu]; simp [mul_comm]
  have h01 := congrArg (fun C : M₂ R => C 0 1) h
  have h10 := congrArg (fun C : M₂ R => C 1 0) h
  simp [traceless, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hb : B 0 1 = t*b := by
    apply ha.mul_left_cancel
    linear_combination -h01 - b*ht
  have hc : B 1 0 = t*c := by
    apply ha.mul_left_cancel
    linear_combination h10 - c*ht
  have hd : B 1 1 = s - t*a := by
    dsimp [s]
    linear_combination ht
  refine ⟨s,t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceless, s, hb, hc, hd] <;> ring

/-- Tangent addition is genuine SL₂ multiplication whenever the coefficient squares to zero. -/
def tangent (q : R) (hq : q*q = 0) (a b c : R) : SL(2, R) :=
  ⟨1 + q • traceless a b c, by
    simp [traceless, Matrix.det_fin_two]
    linear_combination -(a*a+b*c)*hq⟩

theorem tangent_mul (q : R) (hq : q*q = 0) (a b c x y z : R) :
    tangent q hq a b c * tangent q hq x y z =
      tangent q hq (a+x) (b+y) (c+z) := by
  apply SpecialLinearGroup.ext
  intro i j
  change (((1 : M₂ R) + q • traceless a b c) *
      ((1 : M₂ R) + q • traceless x y z)) i j =
    ((1 : M₂ R) + q • traceless (a+x) (b+y) (c+z)) i j
  fin_cases i <;> fin_cases j <;>
    simp [traceless, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (linear_combination (a*x+b*z)*hq) |
      (linear_combination (a*y-b*x)*hq) |
      (linear_combination (c*x-a*z)*hq) |
      (linear_combination (c*y+a*x)*hq)

theorem tangent_commute (q : R) (hq : q*q = 0) (a b c x y z : R) :
    Commute (tangent q hq a b c) (tangent q hq x y z) := by
  change _ * _ = _ * _
  rw [tangent_mul, tangent_mul]
  congr 1 <;> ring

/-- In the requested half-level range, the actual coefficient is square-zero. -/
theorem half_level_square_zero (n l : ℕ) (h : n ≤ 2*l) :
    (3^l : ZMod (3^n)) * 3^l = 0 := by
  rw [← pow_add]
  have hz : ((3^(l+l) : ℕ) : ZMod (3^n)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 3 (by omega))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz

end FractionalDimension.ConductorAlgebra
