import FractionalDimension.AmbientGapActualParameters
import FractionalDimension.EventualLocalizedPhysicalScale
import FractionalDimension.PhysicalSphereParameters

/-! The exact localized parameter application on the SAME original-Gamma family.
The recipe, local-code witness, occurrence labels, physical qubits and ordinary
minimum are retained. Sphere constants and the floor coefficient are derived.
Only the genuine ambient uniform Poincare premise remains in the final theorem. -/
namespace FractionalDimension.ActualLocalizedPhysicalScale
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales Filter CliqueBlowupSpheres
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The full physical-scale conclusions, as outputs rather than an input certificate. -/
def LocalizedApplication (C : StabilizerFamily) (P : PresentationFamily C)
    (beta : ℝ) (h : ∀ m, (C.code m).HasLogical) (L : ℕ → ℕ) : Prop :=
  ∃ cs Cs Cd eta A B : ℝ,
    0 < cs ∧ 0 < Cs ∧ 0 < Cd ∧ 0 < eta ∧ 0 < A ∧ 0 < B ∧
    (∀ m, (distance C h m : ℝ) ≤ Cd*(L m : ℝ)^(beta-1)) ∧
    (∀ m q rad, 1 ≤ rad → rad ≤ L m/4 →
      cs*(rad : ℝ)^(beta-1) ≤ ((sphere (P m).presentation.graph q rad).card : ℝ) ∧
      ((sphere (P m).presentation.graph q rad).card : ℝ) ≤ Cs*(rad : ℝ)^(beta-1)) ∧
    eta ≤ 1/(48*Cd^(1/(beta-1))) ∧ Cs*(2*eta)^(beta-1) ≤ 1/2 ∧
    let cb : ℝ := cs/beta
    let Cb : ℝ := 1+(2 : ℝ)^beta*Cs/beta
    let M : ℕ := ⌈(Cb/cb)*(9 : ℝ)^beta⌉₊
    ∀ᶠ m in atTop,
      1 < distance C h m ∧
      6 ≤ ⌊eta*(distance C h m : ℝ)^(1/(beta-1))⌋₊ ∧
      A*(L m : ℝ) ≤ (⌊eta*(distance C h m : ℝ)^(1/(beta-1))⌋₊ : ℝ) ∧
      (⌊eta*(distance C h m : ℝ)^(1/(beta-1))⌋₊ : ℝ) ≤ B*(L m : ℝ) ∧
      6*⌊eta*(distance C h m : ℝ)^(1/(beta-1))⌋₊ ≤ L m/4 ∧
      ((C.code m).encodedQubits : ℝ)*(distance C h m : ℝ)^(2/(beta-1)) ≤
        (12*(M : ℝ)*((M : ℝ)-1)/eta^2)*(C.n m : ℝ)

section Fixed
variable {beta : ℝ} (hb : 2 < beta) (R : Recipe beta)
    (D : ℕ) (W : Witness D)
    (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
    (invI invJ : Fin (1024*D)≃Fin (1024*D))
local notation "C0" => ConcreteFamily.actualFamily R.S R.ell a b invI invJ
  W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B

/-- The actual native star presentation of precisely this family and recipe. -/
def nativePresentation : PresentationFamily C0 :=
  ConcreteFamily.specifiedPresentation R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
    W.rows.orthogonal_A W.rows.orthogonal_B R.lo_ge (by have := R.hi_eq; omega)
    R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one (by linarith) R.growth rfl
    W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full
    ⟨0,by have := W.positive; omega⟩ ⟨0,by have := W.positive; omega⟩

/-- All shell constants are chosen after the SAME numeric recipe and before
all layers, physical qubits and radii. No new existential recipe is selected. -/
theorem native_sphere_constants :
    ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧
      ∀ m q rad, 1 ≤ rad → rad ≤ (R.S m).length/4 →
        cs*(rad : ℝ)^(beta-1) ≤
          ((sphere (nativePresentation hb R D W a b invI invJ m).presentation.graph q rad).card : ℝ) ∧
        ((sphere (nativePresentation hb R D W a b invI invJ m).presentation.graph q rad).card : ℝ) ≤
          Cs*(rad : ℝ)^(beta-1) := by
  let i0 : Fin (1024*D) := ⟨0,by have := W.positive; omega⟩
  let nu : ℕ := physicalFiberBound
    (I:=Fin (1024*D)) (J:=Fin (1024*D))
    (U:=Fin (Module.finrank F2 W.CA)) (V:=Fin (Module.finrank F2 W.CB))
    (R:=Fin (Module.finrank F2 (GKDistance.binaryDual W.CA)))
    (ZLoc:=Fin (Module.finrank F2 (GKDistance.binaryDual W.CB)))
  let cs := allSphereLower R.lo R.hi (beta-2)
  let Cs := (nu : ℝ)*(allSphereUpper R.lo R.hi (CongruenceDigits.branching R.ell) (beta-2)+1)
  have horder : R.lo ≤ R.hi := by have := R.hi_eq; omega
  obtain ⟨hcs,hCs0⟩ := allSphere_constants_pos R.lo R.hi (CongruenceDigits.branching R.ell)
    (beta-2) (by have := R.lo_ge; omega) (by have := R.lo_ge; omega)
    (by unfold CongruenceDigits.branching; positivity)
  have hnu : (0 : ℝ) < nu := by
    exact_mod_cast physicalFiberBound_pos W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0
  have hCs : 0 < Cs := mul_pos hnu (by linarith)
  have he : (beta-2)+1=beta-1 := by ring
  refine ⟨cs,Cs,hcs,hCs,?_⟩
  intro m q rad hrad hquarter
  have hh := balanced_actual_star_quarter_sphere_bounds (R.S m) R.ell (a m) (b m)
    invI invJ W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    R.ell_pos R.lo_ge horder R.lo_odd R.hi_odd R.theta_nonneg R.theta_le_one
    (by linarith) R.growth m rfl W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full
    i0 i0 q rad hrad hquarter
  set_option backward.isDefEq.respectTransparency false in
    simpa only [nativePresentation,ConcreteFamily.specifiedPresentation,ConcreteFamily.actualStarPresentation,
      cs,Cs,nu,physicalFiberBound,he,Nat.cast_mul,Nat.cast_ofNat] using hh

/-- Genuine actual minimum bounds imply the physical-scale conclusion for
its native star presentation. All eta and sphere data are proved internally. -/
theorem native_localized_application
    (construction : ConstructionInputs C0 beta)
    (parameters : Consequences C0 beta construction.has_logical (fun m => ((R.S m).length : ℝ))) :
    LocalizedApplication C0 (nativePresentation hb R D W a b invI invJ) beta
      construction.has_logical (fun m => (R.S m).length) := by
  obtain ⟨an,Bn,ak,Bk,cd,Cd,_,_,_,_,hcd,hCd,hbounds⟩ := parameters.six_bounds
  obtain ⟨cs,Cs,hcs,hCs,hshell⟩ := native_sphere_constants hb R D W a b invI invJ
  have hd (m : ℕ) : ((C0).code m).DistanceAtLeast (distance C0 construction.has_logical m) :=
    ((C0).code m).ordinaryDistance_certified (construction.has_logical m)
  obtain ⟨eta,A,B,heta,hA,hB,hetaUpper,hetaSmall,hall⟩ :=
    EventualLocalizedPhysicalScale.eventual_actual_floor_and_tradeoff
      (fun m => (nativePresentation hb R D W a b invI invJ m).presentation)
      (fun m => (nativePresentation hb R D W a b invI invJ m).connected)
      (distance C0 construction.has_logical) (fun m => (R.S m).length) hd beta cs Cs cd Cd
      (by linarith) hcs hCs hcd hCd parameters.length_tendsto
      (Eventually.of_forall parameters.length_pos)
      (Eventually.of_forall fun m => (hbounds m).2.2.2.2.1)
      (Eventually.of_forall fun m => (hbounds m).2.2.2.2.2)
      (fun m q rad hrad hr => (hshell m q rad hrad hr).1)
      (fun m q rad hrad hr => (hshell m q rad hrad hr).2)
  exact ⟨cs,Cs,Cd,eta,A,B,hcs,hCs,hCd,heta,hA,hB,
    fun m => (hbounds m).2.2.2.2.2,hshell,hetaUpper,hetaSmall,hall⟩
end Fixed

/-- Same original-Gamma construction, actual parameters and the exact localized
radius application. No local geometry, floor, scale, logical existence or
ordinary-distance estimate is a final hypothesis. -/
theorem exists_actual_parameters_and_localized {beta : ℝ} (hb : 2 < beta)
    {J : Type*} [Fintype J] [Nonempty J]
    (a0 : J → TowerSchreier.ZSL) (inv0 : J → J)
    (hi : Function.Involutive inv0) (ha : ∀ j, a0 (inv0 j) = (a0 j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun j => CongruenceTower.integerReduction u (a0 j)) g) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024*D)≃Fin (1024*D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) ∧
        Consequences C beta construction.has_logical (fun m => ((R.S m).length : ℝ)) ∧
        minimumIntrinsicDimension C = (beta : EReal) ∧
        (∃ P : PresentationFamily C, AssouadDim C.n (presentationGraphs P) = (beta : EReal)) ∧
        LocalizedApplication C (nativePresentation hb R D W a b invI invJ) beta
          construction.has_logical (fun m => (R.S m).length) := by
  obtain ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,parameters,hmin,P,hP⟩ :=
    AmbientGapActualParameters.exists_actual_parameters_and_saturation hb a0 inv0 hi ha g hg ambient
  exact ⟨R,D,W,a,b,invI,invJ,density,hdensity,construction,hformula,parameters,hmin,⟨P,hP⟩,
    native_localized_application hb R D W a b invI invJ construction parameters⟩

end
end FractionalDimension.ActualLocalizedPhysicalScale
#print axioms FractionalDimension.ActualLocalizedPhysicalScale.native_sphere_constants
#print axioms FractionalDimension.ActualLocalizedPhysicalScale.native_localized_application
#print axioms FractionalDimension.ActualLocalizedPhysicalScale.exists_actual_parameters_and_localized
