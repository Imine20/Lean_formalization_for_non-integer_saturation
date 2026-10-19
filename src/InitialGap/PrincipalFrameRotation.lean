import InitialGap.PrincipalLocalWeakTesting

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ENNReal
namespace InitialGap.PrincipalFrameRotation20261016
open AnalyticDensity20261016 PrincipalMeasurableGradient20261016
open PrincipalInvariantEnergy20261016 PrincipalHyperbolicDifferential20261016
open PrincipalCompactEnergy20261016 CanonicalUnfolding20261016

/-- The actual group element taking a lift to the derived measurable section. -/
theorem exists_frameTransport (N : ℕ) (hN : 3 ≤ N) (z : ℍ) :
    ∃ g : CongruenceSubgroup.Gamma N, g • z = selectedLift N hN (principalProjection N z) := by
  have h := Quotient.exact (selectedLift_projection N hN (principalProjection N z))
  exact h

def frameTransport (N : ℕ) (hN : 3 ≤ N) (z : ℍ) : CongruenceSubgroup.Gamma N :=
  Classical.choose (exists_frameTransport N hN z)

lemma frameTransport_spec (N : ℕ) (hN : 3 ≤ N) (z : ℍ) :
    frameTransport N hN z • z = selectedLift N hN (principalProjection N z) :=
  Classical.choose_spec (exists_frameTransport N hN z)

lemma frameTransport_eq_iff (N : ℕ) (hN : 3 ≤ N) (z : ℍ)
    (g : CongruenceSubgroup.Gamma N) :
    frameTransport N hN z = g ↔ selectedLift N hN (principalProjection N z) = g • z := by
  constructor
  · intro h
    rw [← frameTransport_spec, h]
  · intro h
    have hfix : (g⁻¹ * frameTransport N hN z) • z = z := by
      rw [mul_smul, frameTransport_spec, h, inv_smul_smul]
    have he := principal_action_free N hN _ z hfix
    exact (inv_mul_eq_one.mp he).symm

/-- Measurability of the transporter is DERIVED from freeness and the measurable
section, using the countability of the actual integral congruence subgroup. -/
theorem frameTransport_measurable (N : ℕ) (hN : 3 ≤ N)
    [MeasurableSpace (CongruenceSubgroup.Gamma N)] : Measurable (frameTransport N hN) := by
  apply measurable_to_countable'
  intro g
  have he : frameTransport N hN ⁻¹' {g} =
      {z | selectedLift N hN (principalProjection N z) = g • z} := by
    ext z
    exact frameTransport_eq_iff N hN z g
  rw [he]
  have hsel := UpperHalfPlane.continuous_coe.measurable.comp
    ((selectedLift_measurable N hN).comp (principalProjection_measurable N))
  have hact := UpperHalfPlane.continuous_coe.measurable.comp (continuous_const_smul g).measurable
  have hm := measurableSet_eq_fun hsel hact
  convert hm using 1
  ext z
  exact UpperHalfPlane.ext_iff

/-- The normalized actual tangent multiplier is the frame rotation. -/
def frameRotation (N : ℕ) (hN : 3 ≤ N) (z : ℍ) : ℂ :=
  ((z.im / (frameTransport N hN z • z).im : ℝ) : ℂ) *
    mobiusMultiplier (frameTransport N hN z).val z

/-- This phase is a genuine unit rotation, not an arbitrary norm certificate. -/
theorem frameRotation_normSq (N : ℕ) (hN : 3 ≤ N) (z : ℍ) :
    Complex.normSq (frameRotation N hN z) = 1 := by
  have hi : (frameTransport N hN z • z).im =
      transformedHeight ((frameTransport N hN z).val 1 0)
        ((frameTransport N hN z).val 1 1) z.re z.im :=
    actual_im (frameTransport N hN z).val z
  unfold frameRotation
  rw [Complex.normSq_mul, Complex.normSq_ofReal, multiplier_normSq, hi]
  change (z.im / (z.im / denominatorSq _ _ z.re z.im)) *
      (z.im / (z.im / denominatorSq _ _ z.re z.im)) *
      (1 / denominatorSq _ _ z.re z.im ^ 2) = 1
  have hy := z.im_pos.ne'
  have hd := (actual_denominator_pos (frameTransport N hN z).val z).ne'
  field_simp

/-- Exact local-to-frame covariance, independent of the scalar function. -/
theorem frameGradient_rotation (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (z : ℍ) :
    frameGradient N hN f (principalProjection N z) =
      frameRotation N hN z * orthonormalGradient N f z := by
  have he := liftedGradient_equivariant N f hf (frameTransport N hN z) z
  change (((z.im ^ 2 : ℝ) : ℂ) *
      gradientCoordinates (fderiv ℝ (scalarLift N f) (z : ℂ))) *
      mobiusMultiplier (frameTransport N hN z).val z =
    ((((frameTransport N hN z • z).im ^ 2 : ℝ) : ℂ) *
      gradientCoordinates (fderiv ℝ (scalarLift N f)
        ((frameTransport N hN z • z : ℍ) : ℂ))) at he
  change orthonormalGradient N f (selectedLift N hN (principalProjection N z)) = _
  rw [← frameTransport_spec]
  unfold orthonormalGradient frameRotation
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have ht : ((frameTransport N hN z • z).im : ℂ) ≠ 0 := by
    exact_mod_cast (frameTransport N hN z • z).im_pos.ne'
  push_cast at he ⊢
  field_simp
  linear_combination -he

end InitialGap.PrincipalFrameRotation20261016

namespace InitialGap.PrincipalFrameRotation20261016
open AnalyticDensity20261016 PrincipalSmoothAtlas20261016
open PrincipalHyperbolicDifferential20261016

lemma normalizedMultiplier_continuous (N : ℕ) (g : CongruenceSubgroup.Gamma N) :
    Continuous (fun z : ℍ => ((z.im / (g • z).im : ℝ) : ℂ) * mobiusMultiplier g.val z) := by
  have hd : Continuous (fun z : ℍ => (g.val 1 0 : ℂ) * (z : ℂ) + (g.val 1 1 : ℂ)) :=
    (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  have hm : Continuous (fun z : ℍ => mobiusMultiplier g.val z) :=
    continuous_const.div (hd.pow 2) (fun z => pow_ne_zero 2
      (complexMobius_denominator_ne_zero g.val z z.im_pos))
  have hy : Continuous (fun z : ℍ => z.im / (g • z).im) :=
    UpperHalfPlane.continuous_im.div
      (UpperHalfPlane.continuous_im.comp (continuous_const_smul g))
      (fun z => (g • z).im_pos.ne')
  exact (Complex.continuous_ofReal.comp hy).mul hm

/-- Measurable unit rotations relate the selected frame to EVERY actual chart lift. -/
theorem frameRotation_measurable (N : ℕ) (hN : 3 ≤ N) : Measurable (frameRotation N hN) := by
  letI : MeasurableSpace (CongruenceSubgroup.Gamma N) := ⊤
  letI : MeasurableSingletonClass (CongruenceSubgroup.Gamma N) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun p : CongruenceSubgroup.Gamma N × ℍ =>
      ((p.2.im / (p.1 • p.2).im : ℝ) : ℂ) * mobiusMultiplier p.1.val p.2) :=
    measurable_from_prod_countable_right (fun g => (normalizedMultiplier_continuous N g).measurable)
  exact hm.comp ((frameTransport_measurable N hN).prodMk measurable_id)

end InitialGap.PrincipalFrameRotation20261016

namespace InitialGap.PrincipalFrameRotation20261016
open AnalyticDensity20261016 PrincipalMeasurableGradient20261016 PrincipalInvariantEnergy20261016

/-- Measurable inverse rotation recovers the genuine local normalized derivative. -/
theorem orthonormalGradient_from_frame (N : ℕ) (hN : 3 ≤ N)
    (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) (z : ℍ) :
    star (frameRotation N hN z) * frameGradient N hN f (principalProjection N z) =
      orthonormalGradient N f z := by
  rw [frameGradient_rotation N hN f hf z]
  calc
    _ = (frameRotation N hN z * star (frameRotation N hN z)) *
      orthonormalGradient N f z := by ring
    _ = _ := by
      rw [Complex.star_def, Complex.mul_conj, frameRotation_normSq]
      simp

end InitialGap.PrincipalFrameRotation20261016
