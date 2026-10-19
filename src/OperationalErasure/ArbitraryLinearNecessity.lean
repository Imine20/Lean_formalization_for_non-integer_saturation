import OperationalErasure.ProjectionCenter
import OperationalErasure.ActualDensityBridge
import ActualCSSErasureRecovery

/-!
SOURCE ONLY, NOT COMPILED. Necessity for ANY complex-linear erasure decoder.
The final matrix-CSS theorem assumes only actual orthogonality and restoration
of every genuine positive-semidefinite trace-one code-supported state.
No complete positivity, trace preservation, finite Kraus representation,
Knill-Laflamme, scalar-compression, normalizer or basis premise is supplied.
Existing frozen operational-iff sources and their in-flight pilot are unchanged.
-/
namespace OperationalErasure.ArbitraryLinearNecessity
open CSSHilbert FractionalDimension CSSErrorSectors CSSRecoveryCompletion
open ErasureOperators20261016 ActualErasureTwirl
open scoped BigOperators ComplexOrder
noncomputable section

private theorem pauli_star_phase {n : ℕ} (a b : Bits n) :
    star (P a b) = sign (dot b a) • P a b := by
  rw [P_star]
  ext f x
  change sign (dot b x) * f (x+a) =
    sign (dot b a) * (sign (dot b (x+a)) * f (x+a))
  rw [dot_add_right, sign_add]
  symm
  calc
    sign (dot b a) * (sign (dot b x) * sign (dot b a) * f (x+a)) =
        (sign (dot b a) * sign (dot b a)) * (sign (dot b x) * f (x+a)) := by ring
    _ = sign (dot b x) * f (x+a) := by rw [sign_sq, one_mul]

private theorem normalizer_commutes_projection {n : ℕ}
    (CX CZ : Submodule (ZMod 2) (Bits n)) (a b : Bits n)
    (ha : a ∈ perp CZ) (hb : b ∈ perp CX) :
    codeProjection CX CZ * P a b = P a b * codeProjection CX CZ := by
  have hpu : codeProjection CX CZ * P a b * codeProjection CX CZ =
      P a b * codeProjection CX CZ := by
    apply LinearMap.ext
    intro f
    change codeProjection CX CZ (P a b (codeProjection CX CZ f)) =
      P a b (codeProjection CX CZ f)
    exact codeProjection_on_code CX CZ
      ⟨P a b (codeProjection CX CZ f),
        centralizer_preserves CX CZ a b ha hb
          ⟨codeProjection CX CZ f, codeProjection_mem CX CZ f⟩⟩
  have hps : codeProjection CX CZ * star (P a b) * codeProjection CX CZ =
      star (P a b) * codeProjection CX CZ := by
    rw [pauli_star_phase]
    simp only [mul_smul_comm, smul_mul_assoc, hpu]
  have hr : codeProjection CX CZ * P a b * codeProjection CX CZ =
      codeProjection CX CZ * P a b := by
    simpa only [star_mul, codeProjection_self, star_star, mul_assoc] using congrArg star hps
  exact hr.symm.trans hpu

/-- Density-state restoration extends to the entire supported complex matrix
algebra for any complex-linear decoder. The projection properties are derived. -/
theorem actual_linear_density_iff_all_supported {n : ℕ}
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ) :
    (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ →
      D (partialTrace R ρ) = ρ) ↔
    RecoversSupported R (matrixEquiv (codeProjection CX CZ)) D := by
  let Q := matrixEquiv (codeProjection CX CZ)
  have hself : Q.conjTranspose = Q := by
    simpa only [Q, matrixEquiv_star] using congrArg matrixEquiv (codeProjection_self CX CZ)
  have hid : Q * Q = Q := by
    simpa only [Q, matrixEquiv_mul] using congrArg matrixEquiv (codeProjection_sq CX CZ)
  let L := D.comp (actualPartialTraceLinearMap R)
  exact fixed_density_iff_fixed_supported Q hself hid L

/-- Any complex-linear restoration map forces actual binary CSS correctability.
The CSS description is structural; normalizer commutation, information
preservation and scalar action are consequences inside the proof. -/
theorem arbitrary_linear_density_decoder_implies_correctable {n : ℕ}
    (C : BinaryStabilizer n) (CX CZ : Submodule (ZMod 2) (Bits n))
    (horth : CX ≤ perp CZ) (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ →
      D (partialTrace R ρ) = ρ) : C.Correctable R := by
  classical
  have hD := (actual_linear_density_iff_all_supported CX CZ R D).mp hstates
  intro p hsupport hcentral
  obtain ⟨ha, hb⟩ := (centralizer_of_css_stabilizer C CX CZ hs p).mp hcentral
  let Q := matrixEquiv (codeProjection CX CZ)
  let M := matrixEquiv (P p.1 p.2)
  have hself : Q.conjTranspose = Q := by
    simpa only [Q, matrixEquiv_star] using congrArg matrixEquiv (codeProjection_self CX CZ)
  have hid : Q * Q = Q := by
    simpa only [Q, matrixEquiv_mul] using congrArg matrixEquiv (codeProjection_sq CX CZ)
  have hQM : Q * M = M * Q := by
    simpa only [Q, M, matrixEquiv_mul] using
      congrArg matrixEquiv (normalizer_commutes_projection CX CZ p.1 p.2 ha hb)
  have hMQstar : M.conjTranspose * Q = Q * M.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul, hself] using congrArg Matrix.conjTranspose hQM
  have hunit : M.conjTranspose * M = 1 := by
    simpa only [M, matrixEquiv_mul, matrixEquiv_star, matrixEquiv_one] using
      congrArg matrixEquiv (P_star_mul p.1 p.2)
  have hax : extendBits R (restrict R p.1) = p.1 := by
    funext i
    by_cases hi : i ∈ R
    · simp [extendBits, join, restrict, hi]
    · simp [extendBits, join, hi, (hsupport i hi).1]
  have hbx : extendBits R (restrict R p.2) = p.2 := by
    funext i
    by_cases hi : i ∈ R
    · simp [extendBits, join, restrict, hi]
    · simp [extendBits, join, hi, (hsupport i hi).2]
  have hM : U R (restrict R p.1) (restrict R p.2) = M := by
    simp only [U, hax, hbx, M]
  have hcorner : ∀ X : Matrix (Bits n) (Bits n) ℂ,
      Q * X * Q = X → M * X = X * M := by
    intro X hX
    have hconj : Q * (M * X * M.conjTranspose) * Q = M * X * M.conjTranspose := by
      calc
        Q * (M * X * M.conjTranspose) * Q = (Q * M) * X * (M.conjTranspose * Q) := by
          simp only [Matrix.mul_assoc]
        _ = (M * Q) * X * (Q * M.conjTranspose) := by rw [hQM, hMQstar]
        _ = M * (Q * X * Q) * M.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = M * X * M.conjTranspose := by rw [hX]
    have hinv : partialTrace R (M * X * M.conjTranspose) = partialTrace R X := by
      rw [← hM]
      exact partialTrace_local_pauli_conjugation R (restrict R p.1) (restrict R p.2) X
    have he : M * X * M.conjTranspose = X :=
      partialTrace_injective_on_supported R Q D hD _ _ hconj hX hinv
    calc
      M * X = (M * X * M.conjTranspose) * M := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one]
      _ = X * M := congrArg (fun A => A * M) he
  obtain ⟨c, hc⟩ := scalar_on_projection_of_commutes Q M hself hid hcorner
  have hop : codeProjection CX CZ * P p.1 p.2 * codeProjection CX CZ =
      c • codeProjection CX CZ := by
    apply matrixEquiv.injective
    change matrixEquiv (codeProjection CX CZ * P p.1 p.2 * codeProjection CX CZ) =
      matrixEquiv (c • codeProjection CX CZ)
    simpa only [matrixEquiv_mul, map_smul, Q, M] using hc
  have hscalar : compression CX CZ p.1 p.2 = c • LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    have hf := LinearMap.congr_fun hop f.val
    change codeProjection CX CZ (P p.1 p.2 (codeProjection CX CZ f.val)) =
      c • codeProjection CX CZ f.val at hf
    rw [codeProjection_on_code CX CZ f] at hf
    change codeProjection CX CZ (P p.1 p.2 f.val) = c • f.val
    exact hf
  have hp : p.1 ∈ CX ∧ p.2 ∈ CZ :=
    (scalar_centralizer_iff CX CZ horth p.1 p.2 ha hb).mp ⟨c, hscalar⟩
  rw [hs]
  exact hp

/-- Literal finite CSS matrices and their actual code projection. No positive-n,
row independence, logical-dimension, decoder CP/TP/Kraus, or support certificate
is assumed. In particular this necessity needs no theorem representing CPTP maps. -/
theorem actual_css_arbitrary_linear_density_decoder_implies_correctable
    {n xChecks zChecks : ℕ}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (R : Finset (Fin n))
    (D : Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ)
    (hstates : ∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) *
        ρ * matrixEquiv (codeProjection (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)) = ρ →
      D (partialTrace R ρ) = ρ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R := by
  exact arbitrary_linear_density_decoder_implies_correctable
    (CSSMatrices.toBinaryStabilizer HX HZ orth)
    (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)
    (matrix_orthogonality HX HZ orth)
    (CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ orth) R D hstates

end
end OperationalErasure.ArbitraryLinearNecessity
