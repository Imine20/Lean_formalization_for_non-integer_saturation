import InitialGap.ArithmeticDiagonal

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
open Density20261016 ArithmeticPrincipalCount20261016
noncomputable section
open Classical

/-- A constant depending only on the radius of the basepoint ball. -/
def compactFactor (D : ℝ) : ℝ := 4 * Real.cosh (2*D)

lemma compactFactor_ge_four (D : ℝ) : 4 ≤ compactFactor D := by
  dsimp [compactFactor]
  linarith [Real.one_le_cosh (2*D)]

lemma compactFactor_pos (D : ℝ) : 0 < compactFactor D :=
  lt_of_lt_of_le (by norm_num) (compactFactor_ge_four D)

/-- Transport displacement using the actual integral isometric action. -/
lemma compact_cosh_comparison {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) :
    Real.cosh (dist I (g • I)) ≤ 2*Real.cosh (2*D)*Real.cosh (dist z (g • z)) := by
  have ht : Real.cosh (dist I (g • I)) ≤ Real.cosh (2*D + dist z (g • z)) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity : 0 ≤ 2*D + dist z (g • z))]
    exact (displacement_at_I g z).trans (by linarith)
  have hs : Real.sinh (2*D)*Real.sinh (dist z (g • z)) ≤
      Real.cosh (2*D)*Real.cosh (dist z (g • z)) :=
    mul_le_mul (Real.sinh_lt_cosh _).le (Real.sinh_lt_cosh _).le
      (Real.sinh_nonneg_iff.mpr dist_nonneg) (Real.cosh_pos _).le
  rw [Real.cosh_add] at ht
  linarith

lemma compact_entry_square {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) (i j : Fin 2) :
    (g i j : ℝ)^2 ≤ 4*Real.cosh (2*D)*Real.cosh (dist z (g • z)) := by
  have hc := compact_cosh_comparison hD z hz g
  rw [cosh_integral_I] at hc
  nlinarith [integral_entry_sq_le_sum g i j]

lemma compact_entry_sqrt {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ compactFactor D * Real.sqrt (pointPair z (g • z)+1) := by
  have hc := compact_entry_square hD z hz g i j
  have hp : 0 ≤ pointPair z (g • z)+1 := by linarith [pointPair_nonneg z (g • z)]
  have he : Real.cosh (dist z (g • z)) = 2*(pointPair z (g • z)+1)-1 := by
    rw [pointPair_eq]; ring
  rw [he] at hc
  have hA := Real.one_le_cosh (2*D)
  have hcoef : 8*Real.cosh (2*D) ≤ (compactFactor D)^2 := by
    dsimp [compactFactor]; nlinarith [sq_nonneg (Real.cosh (2*D)-1)]
  have hm := mul_le_mul_of_nonneg_right hcoef hp
  have hs := Real.sq_sqrt hp
  apply (sq_le_sq₀ (abs_nonneg _) (by have := compactFactor_pos D; positivity)).mp
  rw [sq_abs, mul_pow, hs]
  nlinarith

lemma compact_height_sqrt {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) :
    (entryHeight (matrixTuple g):ℝ) ≤ compactFactor D * Real.sqrt (pointPair z (g • z)+1) := by
  simp only [entryHeight, matrixTuple, Int.cast_max, Int.cast_abs, max_le_iff]
  exact ⟨compact_entry_sqrt hD z hz g 0 0, compact_entry_sqrt hD z hz g 0 1,
    compact_entry_sqrt hD z hz g 1 0, compact_entry_sqrt hD z hz g 1 1⟩

lemma compact_support_entry {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) (x : ℍ)
    (h1 : pointPair z x ≤ R) (h2 : pointPair (g • z) x ≤ R) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ 2*compactFactor D*(R+1) := by
  have hc := compact_entry_square hD z hz g i j
  have hb := support_cosh_bound hR z (g • z) x h1 h2
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*Real.cosh (2*D) by positivity)
  have hA := Real.one_le_cosh (2*D)
  have hcoef : 8*Real.cosh (2*D) ≤ (compactFactor D)^2 := by
    dsimp [compactFactor]; nlinarith [sq_nonneg (Real.cosh (2*D)-1)]
  have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1+2*R))
  have hsq : (g i j : ℝ)^2 ≤ (compactFactor D*(1+2*R))^2 := by
    nlinarith only [hc,hmul,hm]
  have he : |(g i j : ℝ)| ≤ compactFactor D*(1+2*R) :=
    (sq_le_sq₀ (abs_nonneg _) (by have := compactFactor_pos D; positivity)).mp (by simpa using hsq)
  exact he.trans (by nlinarith [compactFactor_ge_four D])

lemma compact_seed_product_zero {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) (i j : Fin 2)
    (hg : 2*compactFactor D*(R+1) < |(g i j : ℝ)|) (x : ℍ) :
    cutoffSeed R z x * cutoffSeed R (g • z) x = 0 := by
  by_cases h1 : pointPair z x ≤ R
  · have h2 : ¬ pointPair (g • z) x ≤ R := by
      intro h2
      exact (not_lt_of_ge (compact_support_entry hD hR z hz g x h1 h2 i j)) hg
    simp only [cutoffSeed, radialSeed, if_neg h2, mul_zero]
  · simp only [cutoffSeed, radialSeed, if_neg h1, zero_mul]

lemma compact_seedOverlap_height {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (z : ℍ)
    (hz : dist I z ≤ D) (g : IntegralGroup) (hH : 0 < (entryHeight (matrixTuple g):ℝ)) :
    (seedOverlap R z (g • z)).toReal ≤
      128*compactFactor D*(R+1)*(entryHeight (matrixTuple g):ℝ)⁻¹ := by
  have hgeo := seedOverlap_reciprocal hR z (g • z)
  have hheight := compact_height_sqrt hD z hz g
  have hs : 0 < Real.sqrt (pointPair z (g • z)+1) :=
    Real.sqrt_pos.mpr (by linarith [pointPair_nonneg z (g • z)])
  apply hgeo.trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ hs hH]
  nlinarith [mul_le_mul_of_nonneg_left hheight (show 0 ≤ 128*(R+1) by positivity)]

lemma compact_diagonal_finite_sum {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) (r : ℤ)
    (hr : 2*compactFactor D*(R+1) ≤ (r:ℝ)) :
    (overlap N R z z).toReal =
      ∑ g ∈ (principal_box_finite N r).toFinset, (seedOverlap R z (g • z)).toReal := by
  have hzero (g : CongruenceSubgroup.Gamma N)
      (hg : g ∉ (principal_box_finite N r).toFinset) : seedOverlap R z (g • z) = 0 := by
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_forall] at hg
    obtain ⟨i,j,hij⟩ := hg
    have hlarge : 2*compactFactor D*(R+1) < |(g.val i j:ℝ)| := by
      have hcast : (r:ℝ) < |(g.val i j:ℝ)| := by exact_mod_cast (lt_of_not_ge hij)
      exact hr.trans_lt hcast
    change (∫⁻ x, cutoffSeed R z x * cutoffSeed R (g.val • z) x ∂halfPlaneArea) = 0
    simp_rw [compact_seed_product_zero hD hR z hz g.val i j hlarge]
    simp
  have he : overlap N R z z =
      ∑ g ∈ (principal_box_finite N r).toFinset, seedOverlap R z (g • z) := by
    exact tsum_eq_sum (fun g hg => hzero g hg)
  rw [he, ENNReal.toReal_sum]
  intro g hg
  exact seed_product_ne_top hR z (g • z)

/-- Identity and every parabolic/zero-product matrix are retained. -/
theorem compact_diagonal_le_weighted_box {D : ℝ} (hD : 0 ≤ D) (z : ℍ)
    (hz : dist I z ≤ D) (N : ℕ) (hN : 3 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (r : ℤ) (hr : 2*compactFactor D*(R+1) ≤ (r:ℝ)) :
    (overlap N R z z).toReal ≤ 64*(R+1)+128*compactFactor D*(R+1)*reciprocalHeightMass (N:ℤ) r := by
  let s := (principal_box_finite N r).toFinset
  let f := fun g : CongruenceSubgroup.Gamma N => (seedOverlap R z (g • z)).toReal
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by nlinarith [compactFactor_ge_four D, mul_nonneg (compactFactor_pos D).le hR])
  have hid : (1 : CongruenceSubgroup.Gamma N) ∈ s := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  have hidentity : f 1 ≤ 64*(R+1) := by
    have hle : seedOverlap R z z ≤ ∫⁻ x, cutoffSeed R z x ∂halfPlaneArea := by
      apply lintegral_mono
      intro x
      simpa using mul_le_mul_left' (cutoffSeed_le_one R z x) (cutoffSeed R z x)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (cutoff_seed_area_linear hR z))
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
      f g ≤ 128*compactFactor D*(R+1)*(entryHeight (matrixTuple g.val):ℝ)⁻¹ := by
    apply compact_seedOverlap_height hD hR z hz g.val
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
  rw [compact_diagonal_finite_sum hD z hz N hR r hr]
  change (∑ g ∈ s, f g) ≤ _
  rw [← Finset.sum_erase_add _ _ hid]
  have hs : (∑ g ∈ s.erase 1, f g) ≤ 128*compactFactor D*(R+1)*reciprocalHeightMass (N:ℤ) r := by
    calc
      _ ≤ ∑ g ∈ s.erase 1, 128*compactFactor D*(R+1)*(entryHeight (matrixTuple g.val):ℝ)⁻¹ :=
        Finset.sum_le_sum hpoint
      _ = 128*compactFactor D*(R+1)*(∑ g ∈ s.erase 1, (entryHeight (matrixTuple g.val):ℝ)⁻¹) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by have := compactFactor_pos D; positivity)
  linarith


/-- Uniform on the actual closed hyperbolic ball; valid for every R ≥ 0. -/
theorem actual_compact_arithmetic_diagonal (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℝ, 0 ≤ R → ∀ z : ℍ, dist I z ≤ D →
      (overlap N R z z).toReal ≤ C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ)) := by
  have hFpos := compactFactor_pos D
  obtain ⟨B,hB,hbound⟩ := reciprocalHeightMass_uniform_bound ε hε
  let L := 2*compactFactor D+1
  have hL : 1 ≤ L := by dsimp [L]; linarith [compactFactor_ge_four D]
  have hLpos : 0 < L := by linarith
  have hLsub : 0 ≤ L-1 := by linarith
  let K := 128*compactFactor D*B*L^ε
  refine ⟨64+L*K, by dsimp [K]; have := compactFactor_pos D; positivity, ?_⟩
  intro N hN R hR z hz
  let r : ℤ := ⌈2*compactFactor D*(R+1)⌉
  have hr : 2*compactFactor D*(R+1) ≤ (r:ℝ) := Int.le_ceil _
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by nlinarith [compactFactor_ge_four D, mul_nonneg (compactFactor_pos D).le hR])
  have hrupper : (r:ℝ) ≤ L*(R+1) := by
    have hh := Int.ceil_lt_add_one (2*compactFactor D*(R+1))
    dsimp [r]
    dsimp [L]
    linarith
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 < R+1 := by positivity
  have hpower : (r:ℝ)^ε ≤ L^ε*(R+1)^ε := by
    calc
      _ ≤ (L*(R+1))^ε := Real.rpow_le_rpow (by exact_mod_cast (show 0 ≤ r by omega)) hrupper hε.le
      _ = _ := Real.mul_rpow (by linarith) hbase.le
  have hmass := hbound (N:ℤ) r (by exact_mod_cast hN) hr1
  push_cast at hmass
  have hstart := compact_diagonal_le_weighted_box hD z hz N hN hR r hr
  have hmain : (overlap N R z z).toReal ≤
      64*(R+1)+K*(R+1)^ε*(R+1)*(L*(R+1)/(N:ℝ)^3+1/(N:ℝ)) := by
    apply hstart.trans
    have hb := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 128*compactFactor D*(R+1) by have := compactFactor_pos D; positivity)
    have hc : 128*compactFactor D*(R+1)*(B*(r:ℝ)^ε*((r:ℝ)/(N:ℝ)^3+1/(N:ℝ))) ≤
        K*(R+1)^ε*(R+1)*(L*(R+1)/(N:ℝ)^3+1/(N:ℝ)) := by
      dsimp [K]
      calc
        _ ≤ 128*compactFactor D*(R+1)*(B*(L^ε*(R+1)^ε)*(L*(R+1)/(N:ℝ)^3+1/(N:ℝ))) := by gcongr
        _ = _ := by ring
    linarith
  have hp1 : (R+1)^(1+ε) = (R+1)*(R+1)^ε := by
    rw [Real.rpow_add hbase, Real.rpow_one]
  have hp2 : (R+1)^(2+ε) = (R+1)^2*(R+1)^ε := by
    rw [Real.rpow_add hbase, Real.rpow_two]
  apply hmain.trans
  rw [hp1,hp2]
  have hK : 0 < K := by dsimp [K]; have := compactFactor_pos D; positivity
  have h1 : 0 ≤ (R+1)^2*(R+1)^ε/(N:ℝ)^3 := by positivity
  have h2 : 0 ≤ (R+1)*(R+1)^ε/(N:ℝ) := by positivity
  have h3 : 0 ≤ L*K*(R+1) := by positivity
  have h4 : 0 ≤ 64*((R+1)^2*(R+1)^ε/(N:ℝ)^3) := by positivity
  have h5 : 0 ≤ (64+(L-1)*K)*((R+1)*(R+1)^ε/(N:ℝ)) := by positivity
  ring_nf at h3 h4 h5 ⊢
  nlinarith only [h3,h4,h5]


/-- The same bound with the unchanged canonical quotient measure. -/
theorem actual_compact_convolution_square_diagonal (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ hN : 3 ≤ N, ∀ R : ℝ, 0 ≤ R → ∀ z : ℍ, dist I z ≤ D →
      (∫⁻ q, automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
          (principalProjection N z) q *
        automorphicKernel N (cutoffSeed R) (cutoffSeed_invariant R)
          (principalProjection N z) q ∂@principalBundleMeasure N ⟨by omega⟩).toReal ≤
        C*((R+1)+(R+1)^(2+ε)/(N:ℝ)^3+(R+1)^(1+ε)/(N:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := actual_compact_arithmetic_diagonal D hD ε hε
  refine ⟨C,hC,?_⟩
  intro N hN R hR z hz
  letI : NeZero N := ⟨by omega⟩
  rw [cutoff_overlap_unfold]
  exact hbound N hN R hR z hz

end
end InitialGap.SharpKernelCount20261016
