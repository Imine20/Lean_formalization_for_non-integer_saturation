import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Finite Kraus completion. The projection hypotheses are explicit intermediate
linear-algebra inputs, not a general CSS recovery theorem. -/
namespace CSSRecoveryCompletion
noncomputable section
open scoped BigOperators ComplexOrder

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Sum of the actual input matrices. -/
def familySum (Q : ι → Matrix α α ℂ) : Matrix α α ℂ := ∑ s, Q s

def complement (Q : ι → Matrix α α ℂ) : Matrix α α ℂ := 1 - familySum Q

/-- The literal rank-one matrix |psi><e_j| in computational coordinates. -/
def resetRow (ψ : α → ℂ) (j : α) : Matrix α α ℂ :=
  fun a b => if b = j then ψ a else 0

/-- Rank-one reset restricted by the actual complement matrix. -/
def resetKraus (Q : ι → Matrix α α ℂ) (ψ : α → ℂ) (j : α) : Matrix α α ℂ :=
  resetRow ψ j * complement Q

omit [Fintype α] [DecidableEq α] in
lemma familySum_selfAdjoint (Q : ι → Matrix α α ℂ)
    (hQ : ∀ s, (Q s).conjTranspose = Q s) :
    (familySum Q).conjTranspose = familySum Q := by
  simp only [familySum, Matrix.conjTranspose_sum, hQ]

omit [DecidableEq α] in
lemma familySum_idempotent (Q : ι → Matrix α α ℂ)
    (hQ : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0) :
    familySum Q * familySum Q = familySum Q := by
  classical
  unfold familySum
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.mul_sum, Finset.sum_eq_single s]
  · exact hQ s
  · intro t ht hts
    exact horth s t (Ne.symm hts)
  · simp

omit [Fintype α] in
lemma complement_selfAdjoint (Q : ι → Matrix α α ℂ)
    (hQ : ∀ s, (Q s).conjTranspose = Q s) :
    (complement Q).conjTranspose = complement Q := by
  simp only [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    familySum_selfAdjoint Q hQ]

lemma complement_idempotent (Q : ι → Matrix α α ℂ)
    (hQ : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0) :
    complement Q * complement Q = complement Q := by
  unfold complement
  simp only [sub_mul, mul_sub, one_mul, mul_one, familySum_idempotent Q hQ horth,
    sub_self, sub_zero]

/-- A normalized reset vector makes the computational rank-one family complete. -/
lemma resetRow_complete (ψ : α → ℂ)
    (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    (∑ j, (resetRow ψ j).conjTranspose * resetRow ψ j) = 1 := by
  classical
  ext a b
  by_cases hab : a = b
  · subst b
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      resetRow] using hψ
  · rw [Matrix.sum_apply]
    have hz (j : α) : ((resetRow ψ j).conjTranspose * resetRow ψ j) a b = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Matrix.conjTranspose_apply, resetRow]
      split_ifs <;> simp_all
    simp [hz, hab]

/-- All complement-reset Kraus squares sum to the actual complement projection. -/
theorem resetKraus_complete (Q : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (hself : ∀ s, (Q s).conjTranspose = Q s)
    (hidem : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0)
    (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    (∑ j, (resetKraus Q ψ j).conjTranspose * resetKraus Q ψ j) = complement Q := by
  simp only [resetKraus, Matrix.conjTranspose_mul]
  calc
    (∑ j, (complement Q).conjTranspose * (resetRow ψ j).conjTranspose *
      (resetRow ψ j * complement Q)) =
        (complement Q).conjTranspose *
          (∑ j, (resetRow ψ j).conjTranspose * resetRow ψ j) * complement Q := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Matrix.mul_assoc]
    _ = complement Q := by
      rw [resetRow_complete ψ hψ, Matrix.mul_one, complement_selfAdjoint Q hself,
        complement_idempotent Q hidem horth]

/-- The correction and reset outcomes form one actual finite Kraus family. -/
def completedKraus (Q R : ι → Matrix α α ℂ) (ψ : α → ℂ) :
    (ι ⊕ α) → Matrix α α ℂ
  | Sum.inl s => R s
  | Sum.inr j => resetKraus Q ψ j

theorem completedKraus_complete (Q R : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (hself : ∀ s, (Q s).conjTranspose = Q s)
    (hidem : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0)
    (hψ : ∑ a, star (ψ a) * ψ a = 1)
    (hR : ∀ s, (R s).conjTranspose * R s = Q s) :
    (∑ a, (completedKraus Q R ψ a).conjTranspose * completedKraus Q R ψ a) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [completedKraus, hR, resetKraus_complete Q ψ hself hidem horth hψ]
  unfold complement familySum
  abel

lemma complement_mul_of_supported (Q : ι → Matrix α α ℂ) (ρ : Matrix α α ℂ)
    (hρ : familySum Q * ρ = ρ) : complement Q * ρ = 0 := by
  rw [complement, sub_mul, one_mul, hρ, sub_self]

/-- Reset outcomes vanish on every matrix supported in the summed error subspace. -/
theorem resetKraus_mul_of_supported (Q : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (ρ : Matrix α α ℂ) (hρ : familySum Q * ρ = ρ) (j : α) :
    resetKraus Q ψ j * ρ = 0 := by
  rw [resetKraus, Matrix.mul_assoc, complement_mul_of_supported Q ρ hρ, Matrix.mul_zero]

omit [DecidableEq α] in
/-- The normalization premise is derived from a genuine unit Euclidean vector. -/
lemma unitVector_coordinates (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    (∑ a, star (ψ a) * ψ a) = 1 := by
  have hi : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  simpa only [PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def] using hi

/-- Unit-vector form for the actual finite computational Hilbert space. -/
theorem completedKraus_complete_unitVector
    (Q R : ι → Matrix α α ℂ) (ψ : EuclideanSpace ℂ α)
    (hself : ∀ s, (Q s).conjTranspose = Q s)
    (hidem : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0)
    (hψ : ‖ψ‖ = 1)
    (hR : ∀ s, (R s).conjTranspose * R s = Q s) :
    (∑ a, (completedKraus Q R (fun x => ψ x) a).conjTranspose *
      completedKraus Q R (fun x => ψ x) a) = 1 := by
  exact completedKraus_complete Q R _ hself hidem horth
    (unitVector_coordinates ψ hψ) hR

/-- The actual finite rectangular Kraus formula. -/
def krausMap {κ β : Type*} [Fintype κ]
    (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) : Matrix β β ℂ :=
  ∑ k, K k * ρ * (K k).conjTranspose

/-- The finite Kraus formula is a complex linear map on actual matrices. -/
def krausLinearMap {κ β : Type*} [Fintype κ] (K : κ → Matrix β α ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun := krausMap K
  map_add' ρ σ := by
    simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

lemma krausMap_trace {κ β : Type*} [Fintype κ] [Fintype β]
    (K : κ → Matrix β α ℂ)
    (hc : (∑ k, (K k).conjTranspose * K k) = 1) (ρ : Matrix α α ℂ) :
    Matrix.trace (krausMap K ρ) = Matrix.trace ρ := by
  classical
  unfold krausMap
  rw [Matrix.trace_sum]
  conv_lhs => arg 2; ext k; rw [Matrix.trace_mul_cycle]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hc, Matrix.one_mul]

omit [DecidableEq α] in
lemma krausMap_positive {κ β : Type*} [Fintype κ] [Fintype β]
    (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef) :
    (krausMap K ρ).PosSemidef := by
  classical
  unfold krausMap
  suffices hh : ∀ s : Finset κ, (∑ k ∈ s, K k * ρ * (K k).conjTranspose).PosSemidef by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix β β ℂ).PosSemidef)
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using (hρ.mul_mul_conjTranspose_same (K k)).add ih

/-- Matrix amplification by identity on an arbitrary finite ancillary coordinate. -/
def amplify {β γ : Type*} [DecidableEq γ] (K : Matrix β α ℂ) :
    Matrix (β × γ) (α × γ) ℂ :=
  fun v w => if v.2 = w.2 then K v.1 w.1 else 0

/-- Blockwise original Kraus action with the ancillary coordinate left untouched. -/
def amplifiedMap {κ β γ : Type*} [Fintype κ]
    (K : κ → Matrix β α ℂ) (ρ : Matrix (α × γ) (α × γ) ℂ) :
    Matrix (β × γ) (β × γ) ℂ :=
  fun v w => ∑ k, ∑ a, ∑ b, K k v.1 a * ρ (a,v.2) (b,w.2) * star (K k w.1 b)

omit [DecidableEq α] in
lemma amplifiedMap_eq_kraus {κ β γ : Type*}
    [Fintype κ] [Fintype γ] [DecidableEq γ]
    (K : κ → Matrix β α ℂ) (ρ : Matrix (α × γ) (α × γ) ℂ) :
    amplifiedMap K ρ = krausMap (fun k => amplify (γ := γ) (K k)) ρ := by
  classical
  ext v w
  simp only [amplifiedMap, krausMap, Matrix.sum_apply, Matrix.mul_apply, amplify,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul,
    apply_ite, star_zero, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro k hk
  exact Finset.sum_comm

omit [DecidableEq α] in
/-- Genuine complete positivity for every finite ancilla, not an assumed channel field. -/
theorem krausMap_completely_positive {κ β γ : Type*}
    [Fintype κ] [Fintype β] [Fintype γ]
    (K : κ → Matrix β α ℂ) (ρ : Matrix (α × γ) (α × γ) ℂ)
    (hρ : ρ.PosSemidef) : (amplifiedMap K ρ).PosSemidef := by
  classical
  rw [amplifiedMap_eq_kraus]
  exact krausMap_positive _ _ hρ

/-- The constructed completed Kraus family preserves trace on the entire input space. -/
theorem completedMap_trace (Q R : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (hself : ∀ s, (Q s).conjTranspose = Q s)
    (hidem : ∀ s, Q s * Q s = Q s)
    (horth : ∀ s t, s ≠ t → Q s * Q t = 0)
    (hψ : ∑ a, star (ψ a) * ψ a = 1)
    (hR : ∀ s, (R s).conjTranspose * R s = Q s) (ρ : Matrix α α ℂ) :
    Matrix.trace (krausMap (completedKraus Q R ψ) ρ) = Matrix.trace ρ := by
  exact krausMap_trace _ (completedKraus_complete Q R ψ hself hidem horth hψ hR) ρ

/-- All reset terms vanish on a matrix supported by the summed projection. -/
theorem resetMap_of_supported (Q : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (ρ : Matrix α α ℂ) (hρ : familySum Q * ρ = ρ) :
    krausMap (resetKraus Q ψ) ρ = 0 := by
  classical
  unfold krausMap
  apply Finset.sum_eq_zero
  intro j hj
  rw [resetKraus_mul_of_supported Q ψ ρ hρ, Matrix.zero_mul]

/-- Completion does not change the correction action on the actual error subspace. -/
theorem completedMap_of_supported (Q R : ι → Matrix α α ℂ) (ψ : α → ℂ)
    (ρ : Matrix α α ℂ) (hρ : familySum Q * ρ = ρ) :
    krausMap (completedKraus Q R ψ) ρ = krausMap R ρ := by
  classical
  unfold krausMap
  rw [Fintype.sum_sum_type]
  simp only [completedKraus, resetKraus_mul_of_supported Q ψ ρ hρ,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero]

end
end CSSRecoveryCompletion
