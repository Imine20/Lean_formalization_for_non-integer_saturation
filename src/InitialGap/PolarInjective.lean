import InitialGap.PolarCoverage
import InitialGap.PolarFrechet

noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane PositiveKernel20261016 RadialRows20261016

theorem polarPoint_dist {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : dist I (polarPoint t θ) = t := by
  apply cosh_strictMonoOn.injOn dist_nonneg ht
  have h := polarPoint_pointPair t θ
  rw [pointPair_eq] at h
  linarith

theorem polarInverseVector_chart {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    polarInverseVector (polarPoint t θ) =
      (sinh t : ℂ) * ((cos θ : ℂ) + (sin θ : ℂ) * Complex.I) := by
  have hd := (polarDenom_pos t θ).ne'
  apply Complex.ext
  · simp only [polarInverseVector, polarPoint_dist ht, polarPoint_im,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
      add_zero]
    dsimp [polarY, polarDenom]
    field_simp [show cosh t - sinh t * cos θ ≠ 0 from hd]
    <;> ring
  · simp only [polarInverseVector, polarPoint_dist ht, polarPoint_re, polarPoint_im,
      Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
      add_zero, zero_add]
    dsimp [polarX, polarY]
    field_simp [hd]

theorem polarPoint_arg {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Set.Ioc (-π) π) :
    Complex.arg (polarInverseVector (polarPoint t θ)) = θ := by
  rw [polarInverseVector_chart ht.le]
  simpa using Complex.arg_mul_cos_add_sin_mul_I (sinh_pos_iff.mpr ht) hθ

def polarParameterDomain : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioc (-π) π

theorem polarPoint_injOn : Set.InjOn (fun p : ℝ × ℝ => polarPoint p.1 p.2)
    polarParameterDomain := by
  intro p hp q hq he
  dsimp only at he
  have ht : p.1 = q.1 := by
    rw [← polarPoint_dist hp.1.le p.2, ← polarPoint_dist hq.1.le q.2, he]
  have ha := congrArg (fun x => Complex.arg (polarInverseVector x)) he
  dsimp only at ha
  rw [polarPoint_arg hp.1 hp.2, polarPoint_arg hq.1 hq.2] at ha
  exact Prod.ext ht ha

theorem polarAmbient_injOn : Set.InjOn polarAmbient polarParameterDomain := by
  intro p hp q hq he
  apply polarPoint_injOn hp hq
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

end InitialGap.SphericalMultiplier20261016
