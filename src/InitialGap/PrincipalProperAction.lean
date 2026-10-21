import InitialGap.PrincipalCoefficientBounds
import InitialGap.PrincipalBundle

open UpperHalfPlane
namespace InitialGap.PrincipalProperAction20261016
open AnalyticDensity20261016
noncomputable section
set_option maxHeartbeats 800000

/-- Actual compact sets have a common coordinate and inverse-height bound. -/
theorem compact_inBox (K : Set ℍ) (hK : IsCompact K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, InBox M z := by
  obtain ⟨A,hA⟩ := hK.bddAbove_image UpperHalfPlane.continuous_re.abs.continuousOn
  obtain ⟨B,hB⟩ := hK.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
  have hc : Continuous (fun z : ℍ => (1 : ℝ)/z.im) :=
    continuous_const.div UpperHalfPlane.continuous_im (fun z => z.im_pos.ne')
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc.continuousOn
  let M : ℝ := max 1 (max A (max B C))
  have ha : A ≤ M := (le_max_left A (max B C)).trans (le_max_right 1 _)
  have hb : B ≤ M := ((le_max_left B C).trans (le_max_right A _)).trans (le_max_right 1 _)
  have hc' : C ≤ M := ((le_max_right B C).trans (le_max_right A _)).trans (le_max_right 1 _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro z hz
  exact ⟨(hA (Set.mem_image_of_mem _ hz)).trans ha,
    (hB (Set.mem_image_of_mem _ hz)).trans hb,
    (hC (Set.mem_image_of_mem _ hz)).trans hc'⟩

def entries (g : IntegralGroup) : ℤ × ℤ × ℤ × ℤ :=
  (g 0 0,g 0 1,g 1 0,g 1 1)

theorem entries_injective : Function.Injective entries := by
  intro g h he
  rcases Prod.mk_inj.mp he with ⟨h00,he⟩
  rcases Prod.mk_inj.mp he with ⟨h01,he⟩
  rcases Prod.mk_inj.mp he with ⟨h10,h11⟩
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The actual SL2(Z) compact-set transporter is finite. No discreteness or
finite-transporter certificate is an input. -/
theorem integral_finite_transporters (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L) :
    Set.Finite {g : IntegralGroup | (g • ·) '' K ∩ L ≠ ∅} := by
  classical
  obtain ⟨M,hM,hbox⟩ := compact_inBox (K ∪ L) (hK.union hL)
  let B : ℝ := 2*M^3+(M^2+3*M^4)+M^2+(M+M^3)
  have hMp : 0 < M := by linarith
  have hA0 : 0 ≤ 2*M^3 := by positivity
  have hB0 : 0 ≤ M^2+3*M^4 := by positivity
  have hC0 : 0 ≤ M^2 := sq_nonneg _
  have hD0 : 0 ≤ M+M^3 := by positivity
  obtain ⟨R,hR⟩ := exists_nat_ge B
  let I : Set ℤ := Set.Icc (-(R : ℤ)) (R : ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  have hfinite : (I ×ˢ (I ×ˢ (I ×ˢ I))).Finite := hI.prod (hI.prod (hI.prod hI))
  apply Set.Finite.of_injOn (f := entries) ?_ entries_injective.injOn hfinite
  intro g hg
  obtain ⟨w,hwimage,hwL⟩ := Set.nonempty_iff_ne_empty.mpr hg
  obtain ⟨z,hzK,rfl⟩ := hwimage
  have hz : InBox M z := hbox z (Or.inl hzK)
  have hw : InBox M (g • z) := hbox (g • z) (Or.inr hwL)
  obtain ⟨ha,hb,hc,hd⟩ := coefficients_bound g z M hM hz hw
  have ha' : |(g 0 0 : ℝ)| ≤ R := (ha.trans (by dsimp [B]; linarith)).trans hR
  have hb' : |(g 0 1 : ℝ)| ≤ R := (hb.trans (by dsimp [B]; linarith)).trans hR
  have hc' : |(g 1 0 : ℝ)| ≤ R := (hc.trans (by dsimp [B]; linarith)).trans hR
  have hd' : |(g 1 1 : ℝ)| ≤ R := (hd.trans (by dsimp [B]; linarith)).trans hR
  have haZ : |g 0 0| ≤ (R : ℤ) := by exact_mod_cast ha'
  have hbZ : |g 0 1| ≤ (R : ℤ) := by exact_mod_cast hb'
  have hcZ : |g 1 0| ≤ (R : ℤ) := by exact_mod_cast hc'
  have hdZ : |g 1 1| ≤ (R : ℤ) := by exact_mod_cast hd'
  exact ⟨abs_le.mp haZ,abs_le.mp hbZ,abs_le.mp hcZ,abs_le.mp hdZ⟩

instance integralProperlyDiscontinuous : ProperlyDiscontinuousSMul IntegralGroup ℍ where
  finite_disjoint_inter_image hK hL := by
    simpa only [Set.nonempty_iff_ne_empty] using
      (integral_finite_transporters _ _ hK hL)

/-- The same property restricts to the actual principal congruence subgroup. -/
instance principalProperlyDiscontinuous (N : ℕ) :
    ProperlyDiscontinuousSMul (CongruenceSubgroup.Gamma N) ℍ where
  finite_disjoint_inter_image hK hL := by
    apply Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
      (integral_finite_transporters _ _ hK hL)
    intro g hg
    exact Set.nonempty_iff_ne_empty.mp hg

theorem integral_action_continuous (g : IntegralGroup) :
    Continuous (fun z : ℍ => g • z) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun z : ℍ => ((g • z : ℍ) : ℂ))
  simp_rw [← mobius_actual]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (mobius_hasDeriv g z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt

instance principalContinuousAction (N : ℕ) :
    ContinuousConstSMul (CongruenceSubgroup.Gamma N) ℍ where
  continuous_const_smul g := integral_action_continuous g.val

/-- Hausdorffness of the genuine principal orbit quotient, at every level.
This does not assert compactness, a closed form, or a spectral gap. -/
theorem principalSurface_t2 (N : ℕ) : T2Space (PrincipalSurface N) := by
  change T2Space (Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma N) ℍ))
  infer_instance

end
end InitialGap.PrincipalProperAction20261016
