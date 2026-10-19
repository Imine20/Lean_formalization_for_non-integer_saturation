import FractionalDimension.SameFamilyMain
import Bridge
import FractionalDimension.CSSCodeDimension

/-!
Physical Hilbert-space interpretation of the SAME matrix family and ordinary
parameters used by SameFamilyMain. No second code or recipe is selected.
This file proves only interpretation bridges and a conditional assembly; the
original uniform ambient Poincare premise is still explicit and unproved.
-/
namespace FractionalDimension.SameFamilyQuantum
open CSSHilbert SameFamilyMain GammaConstructionData CarrierGeometry CarrierRouter
open KPConstructionRows TannerPhysicalPlacement ActualParameterScales
open scoped Classical
noncomputable section
universe u
set_option maxHeartbeats 2400000

/-- The actual common +1 eigenspace has dimension two to the actual encoded
qubit count. Matrix rows may be dependent or redundant. -/
theorem physical_dimension_eq_pow_encoded {n xChecks zChecks : Nat}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0) :
    Module.finrank Complex (rowCode HX HZ) =
      2 ^ (CSSMatrices.toBinaryStabilizer HX HZ orth).encodedQubits := by
  rw [matrix_physicalDimension HX HZ orth]
  unfold BinaryStabilizer.encodedQubits
  rw [CSSCodeDimension.stabilizer_finrank HX HZ orth]
  congr 1
  omega

/-- Actual nonscalar physical compression distance, with its infinity convention,
is exactly the attained ordinary binary distance when the logical sector exists. -/
theorem quantum_distance_eq_ordinary {n xChecks zChecks : Nat}
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)
    (hlog : (CSSMatrices.toBinaryStabilizer HX HZ orth).HasLogical) :
    quantumDistance HX HZ =
      ((CSSMatrices.toBinaryStabilizer HX HZ orth).ordinaryDistance hlog : WithTop Nat) := by
  obtain ⟨p,hp,hquantum,hmin⟩ := quantumDistance_attained_extended HX HZ orth hlog
  have hord := (CSSMatrices.toBinaryStabilizer HX HZ orth).ordinaryDistance_eq_of_lower_witness
    hlog (pauliWeight p) hmin p hp rfl
  rw [hquantum,hord]

/-- All physical interpretation fields refer to the literal original matrices.
The positivity argument is the same HasLogical witness used by the parameters. -/
structure QuantumInterpretation (M : CSSMatrixFamily)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) : Prop where
  dimension : ∀ m, Module.finrank Complex (rowCode (M.HX m) (M.HZ m)) =
    2 ^ (M.toStabilizerFamily.code m).encodedQubits
  distance : ∀ m, quantumDistance (M.HX m) (M.HZ m) =
    ((M.toStabilizerFamily.code m).ordinaryDistance (hlog m) : WithTop Nat)

/-- These interpretation identities hold for every actual orthogonal CSS family;
no locality, distance lower bound, dimension hypothesis or expansion is assumed. -/
theorem quantumInterpretation (M : CSSMatrixFamily)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) : QuantumInterpretation M hlog :=
  ⟨fun m => physical_dimension_eq_pow_encoded (M.HX m) (M.HZ m) (M.orthogonal m),
   fun m => quantum_distance_eq_ordinary (M.HX m) (M.HZ m) (M.orthogonal m) (hlog m)⟩

/-- Select one family once, retain every simultaneous geometric/operator
conclusion, and interpret its actual k and d in its own physical Hilbert space.
The sole analytic premise remains the original actual uniform ambient gap. -/
theorem exists_same_family_quantum {beta : ℝ} (hb : 2 < beta)
    {J : Type*} [Fintype J] [Nonempty J]
    (a0 : J → TowerSchreier.ZSL) (inv0 : J → J)
    (hi : Function.Involutive inv0) (ha : ∀ j, a0 (inv0 j) = (a0 j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ t, Schreier.Poincare
      (fun j => CongruenceTower.integerReduction t (a0 j)) g) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024*D) ≃ Fin (1024*D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let M := ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let P := ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) ∧
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) ∧ QuantumInterpretation M construction.has_logical := by
  obtain ⟨R,D,W,a,b,invI,invJ,hcode,density,hdensity,construction,hformula,hjoint⟩ :=
    SameFamilyMain.exists_same_family_main.{u} hb a0 inv0 hi ha g hg ambient
  refine ⟨R,D,W,a,b,invI,invJ,hcode,density,hdensity,construction,hformula,hjoint,?_⟩
  exact quantumInterpretation
    (ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B)
    construction.has_logical

end
end FractionalDimension.SameFamilyQuantum
