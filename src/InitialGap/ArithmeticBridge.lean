import InitialGap.SharpMatrixCutoff
import InitialGap.SharpOverlap
import InitialGap.ArithmeticWeightedCount

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
open Density20261016 ArithmeticPrincipalCount20261016
noncomputable section
open Classical

def matrixTuple (g : IntegralGroup) : IntegralTuple :=
  (g 0 0, g 0 1, g 1 0, g 1 1)

lemma matrixTuple_injective : Function.Injective matrixTuple := by
  intro g h he
  have ha := congrArg Prod.fst he
  have hb := congrArg (fun x : IntegralTuple => x.2.1) he
  have hc := congrArg (fun x : IntegralTuple => x.2.2.1) he
  have hd := congrArg (fun x : IntegralTuple => x.2.2.2) he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simpa [matrixTuple] using (by assumption : _)

lemma matrixTuple_one : matrixTuple 1 = (1,0,0,1) := by
  norm_num [matrixTuple]

lemma principal_matrixTuple_mem (N : ℕ) (g : CongruenceSubgroup.Gamma N) (r : ℤ)
    (hb : ∀ i j : Fin 2, |g.val i j| ≤ r) : matrixTuple g.val ∈ matrixBox (N:ℤ) r := by
  obtain ⟨ha,hb',hc,hd⟩ := CongruenceSubgroup.Gamma_mem.mp g.property
  have ha' : (N:ℤ) ∣ g.val 0 0-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simpa using sub_eq_zero.mpr ha)
  have hb'' : (N:ℤ) ∣ g.val 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hb'
  have hc' : (N:ℤ) ∣ g.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hc
  have hd' : (N:ℤ) ∣ g.val 1 1-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simpa using sub_eq_zero.mpr hd)
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · simpa only [matrixTuple, Finset.mem_product, Finset.mem_Icc] using
      And.intro (abs_le.mp (hb 0 0)) (And.intro (abs_le.mp (hb 0 1))
        (And.intro (abs_le.mp (hb 1 0)) (abs_le.mp (hb 1 1))))
  · refine ⟨?_,ha',hb'',hc',hd'⟩
    have h := g.val.property
    rw [Matrix.det_fin_two] at h
    exact h

lemma height_le_two_sqrt (g : IntegralGroup) :
    (entryHeight (matrixTuple g):ℝ) ≤ 2*Real.sqrt (pointPair I (g • I)+1) := by
  simp only [entryHeight, matrixTuple, Int.cast_max, Int.cast_abs, max_le_iff]
  exact ⟨entry_le_two_sqrt_pointPair g 0 0, entry_le_two_sqrt_pointPair g 0 1,
    entry_le_two_sqrt_pointPair g 1 0, entry_le_two_sqrt_pointPair g 1 1⟩

/-- Maximum absolute integral entry, for the actual two-support intersection. -/
theorem support_height_bound {R : ℝ} (hR : 0 ≤ R) (g : IntegralGroup) (x : ℍ)
    (h1 : pointPair I x ≤ R) (h2 : pointPair (g • I) x ≤ R) :
    (entryHeight (matrixTuple g):ℝ) ≤ 4*R+2 := by
  simp only [entryHeight, matrixTuple, Int.cast_max, Int.cast_abs, max_le_iff]
  exact ⟨support_entry_bound hR g x h1 h2 0 0, support_entry_bound hR g x h1 h2 0 1,
    support_entry_bound hR g x h1 h2 1 0, support_entry_bound hR g x h1 h2 1 1⟩

/-- Reciprocal geometric weight, using the actual maximum integral entry height. -/
theorem seedOverlap_reciprocal_height {R : ℝ} (hR : 0 ≤ R) (g : IntegralGroup)
    (hH : 0 < (entryHeight (matrixTuple g):ℝ)) :
    (seedOverlap R I (g • I)).toReal ≤
      256*(R+1)*(entryHeight (matrixTuple g):ℝ)⁻¹ := by
  have hgeo := seedOverlap_reciprocal hR I (g • I)
  have hheight := height_le_two_sqrt g
  have hs : 0 < Real.sqrt (pointPair I (g • I)+1) :=
    Real.sqrt_pos.mpr (by linarith [pointPair_nonneg I (g • I)])
  apply hgeo.trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ hs hH]
  nlinarith [mul_le_mul_of_nonneg_left hheight (show 0 ≤ 128*(R+1) by positivity)]
end
end InitialGap.SharpKernelCount20261016
