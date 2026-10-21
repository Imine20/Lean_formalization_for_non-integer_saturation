import InitialGap.HeightRigidity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

open scoped MatrixGroups
open UpperHalfPlane
namespace InitialGap

/-- Actual integral upper and lower unipotents. -/
def upper (N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, (N : ℤ); 0, 1], by simp⟩
def lower (N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; (N : ℤ), 1], by simp⟩

theorem upper_mem (N : ℕ) : upper N ∈ CongruenceSubgroup.Gamma N := by
  apply CongruenceSubgroup.Gamma_mem.mpr
  simp [upper]
theorem lower_mem (N : ℕ) : lower N ∈ CongruenceSubgroup.Gamma N := by
  apply CongruenceSubgroup.Gamma_mem.mpr
  simp [lower]

theorem upper_action (N : ℕ) (z : ℍ) :
    ((upper N • z : ℍ) : ℂ) = (z : ℂ) + N := by
  rw [coe_specialLinearGroup_apply]
  simp [upper, add_comm]
theorem lower_action (N : ℕ) (z : ℍ) :
    ((lower N • z : ℍ) : ℂ) = (z : ℂ) / ((N : ℂ) * z + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [lower]

theorem upper_re (N : ℕ) (z : ℍ) : (upper N • z).re = z.re + N := by
  change (((upper N • z : ℍ) : ℂ)).re = _
  rw [upper_action]; simp

theorem upper_im (N : ℕ) (z : ℍ) : (upper N • z).im = z.im := by
  change (((upper N • z : ℍ) : ℂ)).im = _
  rw [upper_action]; simp

theorem lower_im (N : ℕ) (z : ℍ) :
    (lower N • z).im = transformedHeight N 1 z.re z.im := by
  change (((lower N • z : ℍ) : ℂ)).im = _
  rw [lower_action, Complex.div_im]
  simp [transformedHeight, Complex.normSq_apply, pow_two]
  <;> ring

/-- Fourier completeness is applied to a genuine continuous circle function.
The coefficient hypothesis is only a uniqueness premise, not arithmetic exclusion. -/
theorem circle_constant {T : ℝ} [Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (h : ∀ n : ℤ, n ≠ 0 → fourierCoeff f n = 0) (x : AddCircle T) :
    f x = fourierCoeff f 0 := by
  have hs : Summable (fourierCoeff f) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    exact h n (by simpa using hn)
  have hp := has_pointwise_sum_fourier_series_of_summable hs x
  have he : (fun i : ℤ => fourierCoeff f i • fourier i x) =
      (fun i : ℤ => if i = 0 then fourierCoeff f 0 else 0) := by
    funext i
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi, h i hi]
  rw [he] at hp
  exact hp.unique (hasSum_ite_eq 0 (fourierCoeff f 0))

end InitialGap

namespace InitialGap
/-- Coordinates with fixed positive height. -/
def point (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨⟨x,y⟩, hy⟩

@[simp] theorem point_re (x y : ℝ) (hy : 0 < y) : (point x y hy).re = x := rfl
@[simp] theorem point_im (x y : ℝ) (hy : 0 < y) : (point x y hy).im = y := rfl

theorem point_eta (z : ℍ) : point z.re z.im z.im_pos = z := by
  apply UpperHalfPlane.ext
  exact Complex.eta _

def Automorphic (N : ℕ) (U : ℍ → ℂ) : Prop :=
  ∀ g ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, U (g • z) = U z

theorem horizontal_periodic (N : ℕ) (U : ℍ → ℂ) (ha : Automorphic N U)
    (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x => U (point x y hy)) (N : ℝ) := by
  intro x
  have hz : upper N • point x y hy = point (x + N) y hy := by
    apply UpperHalfPlane.ext
    rw [upper_action]
    apply Complex.ext <;> simp [point]
  change U (point (x + N) y hy) = U (point x y hy)
  rw [← hz]
  exact ha _ (upper_mem N) _

/-- The quotient lift is continuous because its pullback along the quotient map is. -/
def periodicCircle {T : ℝ} (f : ℝ → ℂ) (hp : Function.Periodic f T)
    (hc : Continuous f) : C(AddCircle T, ℂ) :=
  ⟨hp.lift, by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact hc⟩

@[simp] theorem periodicCircle_coe {T : ℝ} (f : ℝ → ℂ)
    (hp : Function.Periodic f T) (hc : Continuous f) (x : ℝ) :
    periodicCircle f hp hc (x : AddCircle T) = f x := rfl

/-- Continuous sections have continuous horizontal restrictions; no L2 representative
is silently promoted to an exact function. -/
theorem continuous_horizontal (U : ℍ → ℂ) (hc : Continuous U)
    (y : ℝ) (hy : 0 < y) : Continuous (fun x => U (point x y hy)) := by
  apply hc.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
  convert Complex.continuous_ofReal.add (continuous_const : Continuous (fun _ : ℝ => (y : ℂ) * Complex.I)) using 1
  funext x
  apply Complex.ext <;> simp

/-- Exact pointwise uniqueness followed by actual lower-unipotent automorphy.
The vanishing premise is deliberately confined to this intermediate lemma. -/
theorem automorphic_fourier_constant (N : ℕ) (hN : 0 < N)
    (U : ℍ → ℂ) (hc : Continuous U) (ha : Automorphic N U)
    (hv : letI : Fact (0 < (N : ℝ)) := ⟨by exact_mod_cast hN⟩
      ∀ (y : ℝ) (hy : 0 < y) (n : ℤ), n ≠ 0 →
      fourierCoeff (periodicCircle (fun x => U (point x y hy))
        (horizontal_periodic N U ha y hy) (continuous_horizontal U hc y hy)) n = 0)
    (z w : ℍ) : U z = U w := by
  letI : Fact (0 < (N : ℝ)) := ⟨by exact_mod_cast hN⟩
  have hx (x t y : ℝ) (hy : 0 < y) : U (point x y hy) = U (point t y hy) := by
    let f := periodicCircle (fun x => U (point x y hy))
      (horizontal_periodic N U ha y hy) (continuous_horizontal U hc y hy)
    exact (circle_constant f (hv y hy) (x : AddCircle (N : ℝ))).trans
      (circle_constant f (hv y hy) (t : AddCircle (N : ℝ))).symm
  let F : ℝ → ℂ := fun y => if hy : 0 < y then U (point 0 y hy) else 0
  have hF (v : ℍ) : U v = F v.im := by
    dsimp [F]; rw [dif_pos v.im_pos]
    rw [← point_eta v]
    exact hx _ _ _ _
  have hinv : ∀ x y : ℝ, 0 < y → F (transformedHeight N 1 x y) = F y := by
    intro x y hy
    have h := ha _ (lower_mem N) (point x y hy)
    rw [hF, hF, lower_im] at h
    exact h
  rw [hF, hF]
  exact principal_height_invariant_constant F N hN hinv z.im_pos w.im_pos
end InitialGap
