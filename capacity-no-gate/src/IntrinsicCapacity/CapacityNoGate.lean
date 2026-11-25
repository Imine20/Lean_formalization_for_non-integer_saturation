import IntrinsicCapacity.CapacityMetric
import IntrinsicCapacity.CapacityWeakCut
import IntrinsicCapacity.CapacityWeakRate
import IntrinsicCapacity.CapacityWeakSeparator
import FractionalDimension.DistanceMinimum

/-! Intrinsic code capacity I and the no-gate case of intrinsic code capacity II. -/

namespace FractionalDimension.CapacityNoGate

open CapacityMetric CapacityWeak CapacityWeakSeparator

theorem scaleCuts_of_cover {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) {s : ℝ}
    (hcover : UniformComponentCover n (fun m => (P m).graph) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ m, ScaleCutsAt (P m) (ambientBall (P m).graph) K := by
  classical
  obtain ⟨K, hK, hoverlap⟩ := uniform_net_overlap hcover
  refine ⟨K, hK, ?_⟩
  intro m U R hR
  let G := (P m).graph
  obtain ⟨Z, _, hsep, hcoverU⟩ := exists_separated_net G U R
  have hnet : ∀ v ∈ U, ∃ z ∈ Z, radialLabel G R z v ≤ R := by
    intro v hv
    obtain ⟨z, hz, hvball⟩ := hcoverU v hv
    exact ⟨z, hz, (radialLabel_le_iff (by omega : R ≤ 2 * R) z v).mpr hvball⟩
  have hoverlapU (v : Fin (n m)) (_ : v ∈ U) :
      ((Z.filter (fun z => radialLabel G R z v ≤ 2 * R)).card : ℝ) ≤ K := by
    have hsets : (Z.filter (fun z => radialLabel G R z v ≤ 2 * R)) =
        Z ∩ ambientBall G v (2 * R) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_inter,
        radialLabel_le_iff (G := G) (R := R) (t := 2 * R) le_rfl, mem_ambientBall]
      rw [SimpleGraph.edist_comm (G := G) (u := z) (v := v)]
    rw [hsets]
    exact hoverlap m Z R hR hsep v
  obtain ⟨J, blocks, hJ, hblocks, hdis, hno, hloc, hcost⟩ :=
    cut_of_bounded_overlap G (radialLabel G R) U Z R K hR hnet hoverlapU
      (radialLabel_step G R)
  exact ⟨J, Z, blocks, hJ, hblocks, hdis, hno,
    fun z hz v hv => (radialLabel_le_iff le_rfl z v).mp (hloc z hz v hv), hcost⟩

theorem clusterCutData_of_scaleCuts {n : ℕ → ℕ} {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) {beta Cb K : ℝ}
    (hscale : ∀ m, ScaleCutsAt (P m) (ambientBall (P m).graph) K)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta) :
    ClusterCutData n (fun m => (P m).graph) beta Cb K := by
  intro m U R hR
  obtain ⟨J, Z, blocks, hJ, hblocks, hdis, hno, hloc, hcost⟩ := hscale m U R hR
  refine ⟨J, Z, blocks, hJ, hblocks, (by intro z hz w hw hne; exact hdis z hz w hw hne), hno, ?_, hcost⟩
  intro z hz
  calc
    ((blocks z).card : ℝ) ≤ ((ambientBall (P m).graph z (2 * R)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hloc z hz)
    _ ≤ Cb * (2 * (R : ℝ)) ^ beta := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hupper m z (2 * R) (by omega)

/-- The two no-gate conclusions use the same family, actual distance and
generating graph. The cover exponent may differ from the volume exponent. -/
theorem capacity_no_gate {n : ℕ → ℕ} (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m)) (hlogical : ∀ m, (C m).HasLogical)
    {beta Cb : ℝ} (hbeta : 1 < beta) (hCb : 0 < Cb)
    (hcover : ∃ s, UniformComponentCover n (fun m => (P m).graph) s)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta) :
    let d (m : ℕ) := (C m).ordinaryDistance (hlogical m)
    (∃ KI : ℝ, 0 < KI ∧ ∀ m,
      ((C m).encodedQubits : ℝ) * (d m : ℝ) ^ (2 / (beta - 1)) ≤ KI * (n m : ℝ)) ∧
    (∃ KII : ℝ, 0 < KII ∧ ∀ m,
      (d m : ℝ) ^ (beta / (beta - 1)) ≤ KII * (n m : ℝ)) := by
  dsimp only
  let d (m : ℕ) := (C m).ordinaryDistance (hlogical m)
  change (∃ KI : ℝ, 0 < KI ∧ ∀ m,
      ((C m).encodedQubits : ℝ) * (d m : ℝ) ^ (2 / (beta - 1)) ≤ KI * (n m : ℝ)) ∧
    (∃ KII : ℝ, 0 < KII ∧ ∀ m, (d m : ℝ) ^ (beta / (beta - 1)) ≤ KII * (n m : ℝ))
  obtain ⟨s, hcover_s⟩ := hcover
  obtain ⟨K, hK, hscale⟩ := scaleCuts_of_cover P hcover_s
  have hcut := clusterCutData_of_scaleCuts P hscale hupper
  have hsep := hereditarySeparators_of_clusterCutData hbeta hCb hK hcut
  have hd : ∀ m, (C m).DistanceAtLeast (d m) := fun m => (C m).ordinaryDistance_certified (hlogical m)
  have hdpos : ∀ m, 0 < d m := fun m => (C m).ordinaryDistance_pos (hlogical m)
  obtain ⟨Cstar, hCstar, hballs⟩ :=
    correctable_balls_of_hereditarySeparators P d hd hbeta hCb hupper hsep
  exact ⟨rateCapacity_of_scale_cuts_and_correctable_balls C P (fun m => ambientBall (P m).graph)
      d beta K Cstar hbeta hK.le hCstar hdpos hscale hballs,
    capacity_ii_h2_of_clusterCutData P d hlogical hd hbeta hCb hK hcut⟩

end FractionalDimension.CapacityNoGate
