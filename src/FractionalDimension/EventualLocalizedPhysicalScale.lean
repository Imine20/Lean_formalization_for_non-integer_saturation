import FractionalDimension.Minimum
import FractionalDimension.PhysicalScaleApplication
import FractionalDimension.EventualPhysicalScale

/-! The manuscript's physical radius chosen internally, uniformly in the layer.
Every floor, range, distance and coefficient condition is proved from ordinary
power bounds and the actual sphere range. No floor/eta certificate is assumed. -/
namespace FractionalDimension.EventualLocalizedPhysicalScale
open Filter FractionalDimension.LocalizedBound FractionalDimension.PhysicalScaleApplication
open scoped Classical
noncomputable section

/-- One positive coefficient and one pair of comparison constants work for all
sufficiently large layers; the exact factor twelve is retained. -/
theorem eventual_actual_floor_and_tradeoff
    {C : StabilizerFamily} (P : (m : ℕ) → GeneratingPresentation (C.code m))
    (hconn : ∀ m, (P m).graph.Connected)
    (d L : ℕ → ℕ) (hd : ∀ m, (C.code m).DistanceAtLeast (d m))
    (beta cs Cs cd Cd : ℝ) (hbeta : 1 < beta)
    (hcs : 0 < cs) (hCs : 0 < Cs) (hcd : 0 < cd) (hCd : 0 < Cd)
    (hL : Tendsto (fun m => (L m : ℝ)) atTop atTop)
    (hLpos : ∀ᶠ m in atTop, 0 < (L m : ℝ))
    (hlower : ∀ᶠ m in atTop, cd*(L m : ℝ)^(beta-1) ≤ (d m : ℝ))
    (hupper : ∀ᶠ m in atTop, (d m : ℝ) ≤ Cd*(L m : ℝ)^(beta-1))
    (hshellLower : ∀ m q rad, 1 ≤ rad → rad ≤ L m/4 →
      cs*(rad : ℝ)^(beta-1) ≤ ((sphere (P m).graph q rad).card : ℝ))
    (hshellUpper : ∀ m q rad, 1 ≤ rad → rad ≤ L m/4 →
      ((sphere (P m).graph q rad).card : ℝ) ≤ Cs*(rad : ℝ)^(beta-1)) :
    ∃ eta A B : ℝ, 0 < eta ∧ 0 < A ∧ 0 < B ∧
      eta ≤ 1/(48*Cd^(1/(beta-1))) ∧ Cs*(2*eta)^(beta-1) ≤ 1/2 ∧
      let cb : ℝ := cs/beta
      let Cb : ℝ := 1+(2 : ℝ)^beta*Cs/beta
      let M : ℕ := ⌈(Cb/cb)*(9 : ℝ)^beta⌉₊
      ∀ᶠ m in atTop,
        1 < d m ∧
        6 ≤ ⌊eta*(d m : ℝ)^(1/(beta-1))⌋₊ ∧
        A*(L m : ℝ) ≤ (⌊eta*(d m : ℝ)^(1/(beta-1))⌋₊ : ℝ) ∧
        (⌊eta*(d m : ℝ)^(1/(beta-1))⌋₊ : ℝ) ≤ B*(L m : ℝ) ∧
        6*⌊eta*(d m : ℝ)^(1/(beta-1))⌋₊ ≤ L m/4 ∧
        ((C.code m).encodedQubits : ℝ)*(d m : ℝ)^(2/(beta-1)) ≤
          (12*(M : ℝ)*((M : ℝ)-1)/eta^2)*(C.n m : ℝ) := by
  have ha : 0 < beta-1 := by linarith
  obtain ⟨eta,heta,hetaUpper,hetaSmall⟩ := exists_admissible_eta Cd Cs (beta-1) hCd hCs ha
  obtain ⟨A,B,hA,hB,hscale⟩ := eventual_floor_radius_scale
    (fun m => (L m : ℝ)) d (beta-1) cd Cd eta ha hcd hCd heta
    hL hLpos hlower hupper
  have hdgrow : Tendsto (fun m => cd*(L m : ℝ)^(beta-1)) atTop atTop :=
    ((tendsto_rpow_atTop ha).comp hL).const_mul_atTop hcd
  refine ⟨eta,A,B,heta,hA,hB,hetaUpper,hetaSmall,?_⟩
  dsimp only
  filter_upwards [hscale,hupper,hlower,
    hdgrow.eventually (eventually_gt_atTop (1 : ℝ))] with m hm hup hlo hlarge
  have hd1 : 1 < d m := by exact_mod_cast (hlarge.trans_le hlo)
  refine ⟨hd1,hm.2.1,hm.2.2.1,hm.2.2.2,?_,?_⟩
  · exact physical_floor_range eta Cd beta (d m) (L m) heta.le hCd hbeta hup hetaUpper
  · exact physical_scale_parameter_tradeoff (P m) (hconn m) (d m) (L m) (hd m) hd1
      beta cs Cs Cd eta hbeta hcs hCs hCd heta hup
      (hshellLower m) (hshellUpper m) hetaUpper hetaSmall hm.1

end
end FractionalDimension.EventualLocalizedPhysicalScale
#print axioms FractionalDimension.EventualLocalizedPhysicalScale.eventual_actual_floor_and_tradeoff
