import FractionalDimension.SameFamilyQuantum
import ActualCSSErasureRecovery
import LocalConsequences

/-!
Actual retained-to-original CPTP recovery for the SAME matrix family selected by
SameFamilyQuantum. The input is literal computational partial trace. One explicit
Kraus family is fixed before all code-supported matrices and finite ancillas.
The original uniform ambient Poincare premise remains explicit and unproved.
-/
namespace FractionalDimension.ActualSameFamilyRecovery
noncomputable section
open CSSHilbert CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open SameFamilyMain SameFamilyQuantum GammaConstructionData CarrierGeometry CarrierRouter
open KPConstructionRows TannerPhysicalPlacement ActualParameterScales
open scoped Classical BigOperators ComplexOrder
universe u v
set_option maxHeartbeats 2400000

/-- The actual orthogonal projector onto the original common +1 CSS eigenspace. -/
def projection (M : CSSMatrixFamily) (m : ℕ) :
    Matrix (Bits (M.n m)) (Bits (M.n m)) ℂ :=
  matrixEquiv (codeProjection (CSSDistance.rowSpace (M.HX m))
    (CSSDistance.rowSpace (M.HZ m)))

theorem projection_eq_rowCode (M : CSSMatrixFamily) (m : ℕ) :
    projection M m = matrixEquiv ((rowCode (M.HX m) (M.HZ m)).starProjection.toLinearMap) := by
  set_option backward.isDefEq.respectTransparency false in
    unfold projection codeProjection
    rw [rowCode_eq_cosetCode]
    rfl

/-- Finite correction-sector and reinsertion indices, with no supplied decoder. -/
abbrev RecoveryIndex (M : CSSMatrixFamily) (m : ℕ) (R : Finset (Fin (M.n m))) :=
  (Sector (M.toStabilizerFamily.code m) R ⊕ Bits (M.n m)) × Local R

/-- A canonical rectangular Kraus family, independent of correctability proofs. -/
def recoveryKraus (M : CSSMatrixFamily) (m : ℕ) (R : Finset (Fin (M.n m))) :
    RecoveryIndex M m R →
      Matrix (Bits (M.n m)) (ActualErasureTwirl.Complement R) ℂ :=
  CSSRectangularRecovery.erasureRecoveryKraus (M.toStabilizerFamily.code m)
    (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
    (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) R

/-- All channel properties refer to this ONE explicit retained-input channel.
Complete positivity holds for every finite ancilla; recovery holds for every
complex matrix supported on the actual code, including all mixed states. -/
structure RecoveryProperties (M : CSSMatrixFamily) (m : ℕ)
    (R : Finset (Fin (M.n m))) : Prop where
  complete : ∑ a, (recoveryKraus M m R a).conjTranspose * recoveryKraus M m R a = 1
  trace : ∀ τ : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ,
    Matrix.trace (krausMap (recoveryKraus M m R) τ) = Matrix.trace τ
  completely_positive : ∀ (γ : Type v) [Fintype γ]
    (τ : Matrix (ActualErasureTwirl.Complement R × γ) (ActualErasureTwirl.Complement R × γ) ℂ),
    τ.PosSemidef → (amplifiedMap (recoveryKraus M m R) τ).PosSemidef
  recovers : ∀ ρ : Matrix (Bits (M.n m)) (Bits (M.n m)) ℂ,
    projection M m * ρ * projection M m = ρ →
    krausMap (recoveryKraus M m R) (ActualErasureTwirl.partialTrace R ρ) = ρ

/-- Actual binary correctability discharges all hypotheses of the proved
rectangular recovery construction. No syndrome, KL or recovery certificate
is added as an input. Redundant rows and n=0 are permitted. -/
theorem recoveryProperties (M : CSSMatrixFamily) (m : ℕ)
    (R : Finset (Fin (M.n m))) (hc : (M.toStabilizerFamily.code m).Correctable R) :
    RecoveryProperties.{v} M m R := by
  have hs : (M.toStabilizerFamily.code m).stabilizer =
      (CSSDistance.rowSpace (M.HX m)).prod (CSSDistance.rowSpace (M.HZ m)) :=
    CSSDistance.stabilizer_eq_prod_rowSpaces (M.HX m) (M.HZ m) (M.orthogonal m)
  let targetFintype : Fintype (RecoveryIndex M m R) := inferInstance
  let helperFintype : Fintype (RecoveryIndex M m R) :=
    @instFintypeProd
      (Sector (M.toStabilizerFamily.code m) R ⊕ Bits (M.toStabilizerFamily.n m))
      (Local R)
      (@instFintypeSum
        (Sector (M.toStabilizerFamily.code m) R)
        (Bits (M.toStabilizerFamily.n m))
        (CSSErrorSectors.sectorFintype (M.toStabilizerFamily.code m) R)
        Pi.instFintype)
      Pi.instFintype
  have hEnum : helperFintype = targetFintype := Subsingleton.elim _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h :
        (letI : Fintype (RecoveryIndex M m R) := helperFintype
         (∑ a, (recoveryKraus M m R a).conjTranspose * recoveryKraus M m R a) = 1) := by
      exact CSSRectangularRecovery.erasureRecoveryKraus_complete
        (M.toStabilizerFamily.code m)
        (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
        (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) hs R hc
    rw [hEnum] at h
    exact h
  · intro τ
    have h :
        (letI : Fintype (RecoveryIndex M m R) := helperFintype
         Matrix.trace (krausMap (recoveryKraus M m R) τ) = Matrix.trace τ) := by
      exact CSSRectangularRecovery.erasureRecovery_trace
        (M.toStabilizerFamily.code m)
        (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
        (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) hs R hc τ
    rw [hEnum] at h
    exact h
  · intro γ inst τ hτ
    have h :
        (letI : Fintype (RecoveryIndex M m R) := helperFintype
         (amplifiedMap (recoveryKraus M m R) τ).PosSemidef) := by
      exact CSSRectangularRecovery.erasureRecovery_completely_positive
        (M.toStabilizerFamily.code m)
        (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
        (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) R τ hτ
    rw [hEnum] at h
    exact h
  · intro ρ hρ
    have h :
        (letI : Fintype (RecoveryIndex M m R) := helperFintype
         krausMap (recoveryKraus M m R) (ActualErasureTwirl.partialTrace R ρ) = ρ) := by
      exact CSSRectangularRecovery.erasureRecovery_corrects
        (M.toStabilizerFamily.code m)
        (CSSDistance.rowSpace (M.HX m)) (CSSDistance.rowSpace (M.HZ m))
        (matrix_orthogonality (M.HX m) (M.HZ m) (M.orthogonal m)) hs R hc ρ hρ
    rw [hEnum] at h
    exact h

/-- The strict threshold is the TRUE attained ordinary minimum, not a certified
ceiling lower sequence. The actual code-distance proof derives correctability. -/
theorem recoveryProperties_of_card_lt_ordinaryDistance (M : CSSMatrixFamily) (m : ℕ)
    (hlog : (M.toStabilizerFamily.code m).HasLogical)
    (R : Finset (Fin (M.n m)))
    (hR : R.card < (M.toStabilizerFamily.code m).ordinaryDistance hlog) :
    RecoveryProperties.{v} M m R :=
  recoveryProperties M m R ((M.toStabilizerFamily.code m).correctable_of_card_lt_distance _
    ((M.toStabilizerFamily.code m).ordinaryDistance_certified hlog) R hR)

/-- All local operators, not only Paulis, have the same actual detection minimum. -/
theorem localOperatorDistance_eq_ordinary (M : CSSMatrixFamily) (m : ℕ)
    (hlog : (M.toStabilizerFamily.code m).HasLogical) :
    CSSHilbert.localOperatorDistance (M.HX m) (M.HZ m) =
      ((M.toStabilizerFamily.code m).ordinaryDistance hlog : WithTop ℕ) := by
  rw [CSSHilbert.localOperatorDistance_eq_quantumDistance]
  exact SameFamilyQuantum.quantum_distance_eq_ordinary (M.HX m) (M.HZ m) (M.orthogonal m) hlog

/-- Simultaneous recovery and physical-distance interpretation on one matrix family. -/
structure FamilyRecovery (M : CSSMatrixFamily)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) : Prop where
  correctable : ∀ m (R : Finset (Fin (M.n m))),
    (M.toStabilizerFamily.code m).Correctable R → RecoveryProperties.{v} M m R
  smaller_than_distance : ∀ m (R : Finset (Fin (M.n m))),
    R.card < (M.toStabilizerFamily.code m).ordinaryDistance (hlog m) →
      RecoveryProperties.{v} M m R
  operator_distance : ∀ m, CSSHilbert.localOperatorDistance (M.HX m) (M.HZ m) =
    ((M.toStabilizerFamily.code m).ordinaryDistance (hlog m) : WithTop ℕ)

theorem familyRecovery (M : CSSMatrixFamily)
    (hlog : ∀ m, (M.toStabilizerFamily.code m).HasLogical) : FamilyRecovery.{v} M hlog :=
  ⟨fun m R hc => recoveryProperties M m R hc,
   fun m R hR => recoveryProperties_of_card_lt_ordinaryDistance M m (hlog m) R hR,
   fun m => localOperatorDistance_eq_ordinary M m (hlog m)⟩

/-- Select the original code family ONCE, retain all joint geometric/operator
and actual Hilbert dimension conclusions, and append genuine retained-to-original
CPTP erasure recovery for all correctable regions and all smaller-than-distance
regions. The sole analytic assumption is still the genuine uniform ambient gap. -/
theorem exists_same_family_recovery {beta : ℝ} (hb : 2 < beta)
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
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) ∧
        QuantumInterpretation M construction.has_logical ∧
        FamilyRecovery.{v} M construction.has_logical := by
  obtain ⟨R,D,W,a,b,invI,invJ,hcode,density,hdensity,construction,hformula,hjoint,hquantum⟩ :=
    SameFamilyQuantum.exists_same_family_quantum.{u} hb a0 inv0 hi ha g hg ambient
  exact ⟨R,D,W,a,b,invI,invJ,hcode,density,hdensity,construction,hformula,hjoint,hquantum,
    familyRecovery (ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B)
      construction.has_logical⟩

end
end FractionalDimension.ActualSameFamilyRecovery
