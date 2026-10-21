import OperationalErasure.ArbitraryLinearNecessity

/-!
SOURCE CANDIDATE ONLY: not elaborated or kernel accepted.
Abstract finite-matrix CPTP erasure recovery, with no Kraus-representation
assumption in the definition or in the necessary implication.
The amplification is the literal action on each ancillary matrix block.
-/
namespace OperationalErasure.AbstractCPTP
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open scoped BigOperators ComplexOrder
noncomputable section

/-- The identity amplification of an arbitrary complex-linear matrix map.
The ancillary pair (u.2,v.2) is held fixed while D acts on the physical block. -/
def blockAmplify {α β : Type*}
    (D : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (m : ℕ)
    (ρ : Matrix (α × Fin m) (α × Fin m) ℂ) :
    Matrix (β × Fin m) (β × Fin m) ℂ :=
  fun u v => D (fun a b => ρ (a,u.2) (b,v.2)) u.1 v.1

/-- Genuine finite-matrix CPTP: complex linearity is in D's type, trace is
preserved on EVERY input, and EVERY finite identity amplification preserves PSD.
There is no recovery clause or finite-Kraus representability clause here. -/
def IsCPTP {α β : Type*} [Fintype α] [Fintype β]
    (D : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  (∀ τ : Matrix α α ℂ, Matrix.trace (D τ) = Matrix.trace τ) ∧
  (∀ (m : ℕ) (ρ : Matrix (α × Fin m) (α × Fin m) ℂ),
    ρ.PosSemidef → (blockAmplify D m ρ).PosSemidef)

/-- For a Kraus map the abstract block amplification is exactly the existing
literal finite-ancilla amplification, not an assumed positivity certificate. -/
theorem blockAmplify_krausLinearMap {α β κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Fintype κ]
    (K : κ → Matrix β α ℂ) (m : ℕ)
    (ρ : Matrix (α × Fin m) (α × Fin m) ℂ) :
    blockAmplify (krausLinearMap K) m ρ = amplifiedMap K ρ := by
  classical
  ext u v
  change (krausMap K (fun a b => ρ (a,u.2) (b,v.2))) u.1 v.1 =
    ∑ k, ∑ a, ∑ b, K k u.1 a * ρ (a,u.2) (b,v.2) * star (K k v.1 b)
  simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = ∑ b : α, ∑ a : α,
        K k u.1 a * ρ (a,u.2) (b,v.2) * star (K k v.1 b) := by
      apply Finset.sum_congr rfl
      intro b hb
      change (∑ a : α, K k u.1 a * ρ (a,u.2) (b,v.2)) *
          star (K k v.1 b) =
        ∑ a : α, K k u.1 a * ρ (a,u.2) (b,v.2) * star (K k v.1 b)
      rw [Finset.sum_mul]
    _ = _ := Finset.sum_comm

/-- Completeness of a supplied finite Kraus family DERIVES the genuine abstract
CP/TP predicates. This lemma is only a sufficient construction method. -/
theorem finiteKraus_isCPTP {α β κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Fintype κ]
    (K : κ → Matrix β α ℂ) (hcomplete : (∑ k, (K k).conjTranspose * K k) = 1) :
    IsCPTP (krausLinearMap K) := by
  classical
  constructor
  · intro τ
    exact krausMap_trace K hcomplete τ
  · intro m ρ hρ
    rw [blockAmplify_krausLinearMap]
    exact krausMap_completely_positive K ρ hρ

/-- Actual binary CSS erasure correctability iff some ABSTRACT CPTP map restores
all actual PSD trace-one code states. The existential map is arbitrary and has
no Kraus-representation premise. The sufficient witness is constructed from the
existing explicit recovery; the necessary direction uses ONLY its linearity. -/
theorem css_abstract_cptp_erasure_iff {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∃ D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ]
        Matrix (Bits n) (Bits n) ℂ,
      IsCPTP D ∧
      (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
        ρ.PosSemidef → Matrix.trace ρ = 1 →
        matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
          ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
        D (partialTrace R ρ) = ρ) := by
  classical
  constructor
  · intro hcorrect
    obtain ⟨K, hcomplete, hrec⟩ :=
      CSSRectangularRecovery.actual_css_erasure_recovery HX HZ orth R hcorrect
    refine ⟨krausLinearMap K, finiteKraus_isCPTP K hcomplete, ?_⟩
    intro ρ _ _ hρ
    exact hrec ρ hρ
  · rintro ⟨D, _, hstates⟩
    exact OperationalErasure.ArbitraryLinearNecessity.actual_css_arbitrary_linear_density_decoder_implies_correctable
      HX HZ orth R D hstates

end
end OperationalErasure.AbstractCPTP
