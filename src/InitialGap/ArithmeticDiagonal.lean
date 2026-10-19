import InitialGap.ArithmeticBridge

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
open Density20261016 ArithmeticPrincipalCount20261016
noncomputable section
open Classical

lemma principal_box_finite (N : ℕ) (r : ℤ) :
    {g : CongruenceSubgroup.Gamma N | ∀ i j : Fin 2, |g.val i j| ≤ r}.Finite := by
  apply Set.Finite.of_injOn (f := fun g : CongruenceSubgroup.Gamma N => matrixTuple g.val)
    (t := {x | x ∈ matrixBox (N:ℤ) r})
  · intro g hg
    exact principal_matrixTuple_mem N g r hg
  · intro g hg h hh he
    exact Subtype.ext (matrixTuple_injective he)
  · exact (matrixBox (N:ℤ) r).finite_toSet

/-- Exact finite support uses entries of group elements, never occurrence words. -/
lemma diagonal_finite_sum (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (r : ℤ)
    (hr : 4*R+2 ≤ (r:ℝ)) :
    (overlap N R I I).toReal =
      ∑ g ∈ (principal_box_finite N r).toFinset, (seedOverlap R I (g • I)).toReal := by
  have hzero (g : CongruenceSubgroup.Gamma N)
      (hg : g ∉ (principal_box_finite N r).toFinset) : seedOverlap R I (g • I) = 0 := by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_forall] at hg
    obtain ⟨i,j,hij⟩ := hg
    have hlarge : 4*R+2 < |(g.val i j:ℝ)| := by
      have hcast : (r:ℝ) < |(g.val i j:ℝ)| := by exact_mod_cast (lt_of_not_ge hij)
      exact hr.trans_lt hcast
    change (∫⁻ x, cutoffSeed R I x * cutoffSeed R (g.val • I) x ∂halfPlaneArea) = 0
    simp_rw [seed_product_zero_of_entry_large hR g.val i j hlarge]
    simp
  have he : overlap N R I I =
      ∑ g ∈ (principal_box_finite N r).toFinset, seedOverlap R I (g • I) := by
    exact tsum_eq_sum (fun g hg => hzero g hg)
  rw [he, ENNReal.toReal_sum]
  intro g hg
  exact seed_product_ne_top hR I (g • I)

/-- Identity and every parabolic/zero-product matrix are retained. -/
theorem diagonal_le_weighted_box (N : ℕ) (hN : 3 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (r : ℤ) (hr : 4*R+2 ≤ (r:ℝ)) :
    (overlap N R I I).toReal ≤ 64*(R+1)+256*(R+1)*reciprocalHeightMass (N:ℤ) r := by
  let s := (principal_box_finite N r).toFinset
  let f := fun g : CongruenceSubgroup.Gamma N => (seedOverlap R I (g • I)).toReal
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  have hid : (1 : CongruenceSubgroup.Gamma N) ∈ s := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  have hidentity : f 1 ≤ 64*(R+1) := by
    have hle : seedOverlap R I I ≤ ∫⁻ x, cutoffSeed R I x ∂halfPlaneArea := by
      apply lintegral_mono
      intro x
      simpa using mul_le_mul_left' (cutoffSeed_le_one R I x) (cutoffSeed R I x)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (cutoff_seed_area_linear hR I))
    rw [ENNReal.toReal_ofReal (show 0 ≤ 64*(R+1) by positivity)] at hh
    simpa only [f, one_smul] using hh
  have hmem (g : CongruenceSubgroup.Gamma N) (hg : g ∈ s.erase 1) :
      matrixTuple g.val ∈ nonidentityBox (N:ℤ) r := by
    obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
    apply Finset.mem_erase.mpr
    refine ⟨?_, principal_matrixTuple_mem N g r (by simpa [s] using hg)⟩
    intro he
    have : g.val = 1 := matrixTuple_injective (he.trans matrixTuple_one.symm)
    exact hne (Subtype.ext this)
  have hpoint (g : CongruenceSubgroup.Gamma N) (hg : g ∈ s.erase 1) :
      f g ≤ 256*(R+1)*(entryHeight (matrixTuple g.val):ℝ)⁻¹ := by
    apply seedOverlap_reciprocal_height hR g.val
    have hh := entryHeight_at_least_level (show (3:ℤ) ≤ N by exact_mod_cast hN) (hmem g hg)
    exact_mod_cast (show (0:ℤ) < entryHeight (matrixTuple g.val) by omega)
  have hsum : ∑ g ∈ s.erase 1, (entryHeight (matrixTuple g.val):ℝ)⁻¹ ≤
      reciprocalHeightMass (N:ℤ) r := by
    let image := (s.erase 1).image (fun g => matrixTuple g.val)
    have hin : Function.Injective (fun g : CongruenceSubgroup.Gamma N => matrixTuple g.val) :=
      fun g h he => Subtype.ext (matrixTuple_injective he)
    have him : image ⊆ nonidentityBox (N:ℤ) r := by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
      exact hmem g hg
    calc
      _ = ∑ x ∈ image, (entryHeight x:ℝ)⁻¹ := (Finset.sum_image (fun _ _ _ _ he => hin he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg him (fun x hx hn => by
        apply inv_nonneg.mpr
        exact_mod_cast ((abs_nonneg x.1).trans (le_max_left |x.1| _)))
  rw [diagonal_finite_sum N hR r hr]
  change (∑ g ∈ s, f g) ≤ _
  rw [← Finset.sum_erase_add _ _ hid]
  have hs : (∑ g ∈ s.erase 1, f g) ≤ 256*(R+1)*reciprocalHeightMass (N:ℤ) r := by
    calc
      _ ≤ ∑ g ∈ s.erase 1, 256*(R+1)*(entryHeight (matrixTuple g.val):ℝ)⁻¹ :=
        Finset.sum_le_sum hpoint
      _ = 256*(R+1)*(∑ g ∈ s.erase 1, (entryHeight (matrixTuple g.val):ℝ)⁻¹) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-- The true arithmetic diagonal estimate for the original periodization. -/
theorem actual_arithmetic_diagonal (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℝ, 0 ≤ R →
      (overlap N R I I).toReal ≤ C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ)) := by
  obtain ⟨B,hB,hbound⟩ := reciprocalHeightMass_uniform_bound ε hε
  let K := 256*B*(5:ℝ)^ε
  refine ⟨64+5*K, by dsimp [K]; positivity, ?_⟩
  intro N hN R hR
  let r : ℤ := ⌈4*R+2⌉
  have hr : 4*R+2 ≤ (r:ℝ) := Int.le_ceil _
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  have hrupper : (r:ℝ) ≤ 5*(R+1) := by
    have hh := Int.ceil_lt_add_one (4*R+2)
    dsimp [r]
    linarith
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 < R+1 := by positivity
  have hpower : (r:ℝ)^ε ≤ (5:ℝ)^ε*(R+1)^ε := by
    calc
      _ ≤ (5*(R+1))^ε := Real.rpow_le_rpow (by exact_mod_cast (show 0 ≤ r by omega)) hrupper hε.le
      _ = _ := Real.mul_rpow (by norm_num) hbase.le
  have hmass := hbound (N:ℤ) r (by exact_mod_cast hN) hr1
  push_cast at hmass
  have hstart := diagonal_le_weighted_box N hN hR r hr
  have hmain : (overlap N R I I).toReal ≤
      64*(R+1)+K*(R+1)^ε*(R+1)*(5*(R+1)/(N:ℝ)^3+1/(N:ℝ)) := by
    apply hstart.trans
    have hb := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 256*(R+1) by positivity)
    have hc : 256*(R+1)*(B*(r:ℝ)^ε*((r:ℝ)/(N:ℝ)^3+1/(N:ℝ))) ≤
        K*(R+1)^ε*(R+1)*(5*(R+1)/(N:ℝ)^3+1/(N:ℝ)) := by
      dsimp [K]
      calc
        _ ≤ 256*(R+1)*(B*((5:ℝ)^ε*(R+1)^ε)*(5*(R+1)/(N:ℝ)^3+1/(N:ℝ))) := by gcongr
        _ = _ := by ring
    linarith
  have hp1 : (R+1)^(1+ε) = (R+1)*(R+1)^ε := by
    rw [Real.rpow_add hbase, Real.rpow_one]
  have hp2 : (R+1)^(2+ε) = (R+1)^2*(R+1)^ε := by
    rw [Real.rpow_add hbase, Real.rpow_two]
  apply hmain.trans
  rw [hp1,hp2]
  have hK : 0 < K := by dsimp [K]; positivity
  have h1 : 0 ≤ (R+1)^2*(R+1)^ε/(N:ℝ)^3 := by positivity
  have h2 : 0 ≤ (R+1)*(R+1)^ε/(N:ℝ) := by positivity
  have h3 : 0 ≤ 5*K*(R+1) := by positivity
  have h4 : 0 ≤ 64*((R+1)^2*(R+1)^ε/(N:ℝ)^3) := by positivity
  have h5 : 0 ≤ (64+4*K)*((R+1)*(R+1)^ε/(N:ℝ)) := by positivity
  ring_nf at h3 h4 h5 ⊢
  nlinarith only [h3,h4,h5]

/-- The identical estimate on the original canonical quotient convolution square. -/
theorem actual_convolution_square_diagonal (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ hN : 3 ≤ N, ∀ R : ℝ, 0 ≤ R →
      (∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
          (principalProjection N I) q *
        automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
          (principalProjection N I) q ∂@principalBundleMeasure N ⟨by omega⟩).toReal ≤
        C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := actual_arithmetic_diagonal ε hε
  refine ⟨C,hC,?_⟩
  intro N hN R hR
  letI : NeZero N := ⟨by omega⟩
  rw [cutoff_overlap_unfold]
  exact hbound N hN R hR

end
end InitialGap.SharpKernelCount20261016
