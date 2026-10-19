import Region
import CSSSectorOperators

/-! Actual computational partial trace and rectangular reinsertion matrices. -/
namespace ActualErasureTwirl
open CSSHilbert ErasureOperators20261016
open scoped BigOperators
noncomputable section
variable {n : ℕ} (R : Finset (Fin n))

abbrev Full := Bits n
abbrev Local := B (Region R)
abbrev Complement := B (Outside R)

def d : ℕ := Fintype.card (Local R)
lemma d_pos : 0 < d R := Fintype.card_pos
lemma d_complex_ne_zero : (d R : ℂ) ≠ 0 := by exact_mod_cast (d_pos R).ne'

/-- Literal computational insertion of a fixed erased-region basis vector. -/
def V (t : Local R) : Matrix (Bits n) (Complement R) ℂ :=
  fun x v => if x = join R t v then 1 else 0

/-- Actual rectangular partial-trace Kraus matrix. -/
def E (u : Local R) : Matrix (Complement R) (Bits n) ℂ := (V R u).conjTranspose

/-- The usual computational partial trace, not an erasure/recovery certificate. -/
def partialTrace (ρ : Matrix (Bits n) (Bits n) ℂ) : Matrix (Complement R) (Complement R) ℂ :=
  fun v w => ∑ u : Local R, ρ (join R u v) (join R u w)

/-- Exactly the same canonical signed Pauli matrices as the recovery construction. -/
def U (a b : Local R) : Matrix (Bits n) (Bits n) ℂ :=
  CSSErrorSectors.matrixEquiv (CSSHilbert.P (extendBits R a) (extendBits R b))

lemma split_eq_iff (x : Bits n) (u : Local R) (v : Complement R) :
    x = join R u v ↔ restrict R x = u ∧ outside R x = v := by
  constructor
  · rintro rfl
    exact ⟨restrict_join R u v,outside_join R u v⟩
  · rintro ⟨hu,hv⟩
    calc
      x = join R (restrict R x) (outside R x) := (join_split R x).symm
      _ = join R u v := by rw [hu,hv]

@[simp] lemma E_apply (u : Local R) (v : Complement R) (x : Bits n) :
    E R u v x = if x=join R u v then 1 else 0 := by
  simp [E,V,Matrix.conjTranspose_apply]

lemma V_star_mul_self (t : Local R) : (V R t).conjTranspose * V R t = 1 := by
  classical
  have hi (v w : Complement R) : join R t v = join R t w ↔ v=w := by
    constructor
    · intro h
      simpa only [outside_join] using congrArg (outside R) h
    · rintro rfl
      rfl
  ext v w
  simp [Matrix.mul_apply,V,Matrix.conjTranspose_apply,hi,Matrix.one_apply,eq_comm]

lemma sum_join (f : Bits n → ℂ) :
    (∑ u : Local R, ∑ v : Complement R, f (join R u v)) = ∑ x : Bits n, f x := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (coordinateSplit R).symm f

lemma star_delta (p : Prop) [Decidable p] :
    star (if p then (1:ℂ) else 0) = if p then (1:ℂ) else 0 := by
  split_ifs <;> simp

lemma insertion_complete : (∑ t : Local R, V R t * (V R t).conjTranspose) = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,V,
    star_delta]
  change (∑ t : Local R, ∑ v : Complement R,
    (if x=join R t v then (1:ℂ) else 0)*(if y=join R t v then (1:ℂ) else 0)) = _
  rw [sum_join R (fun z => (if x=z then (1:ℂ) else 0)*(if y=z then (1:ℂ) else 0))]
  simp [Matrix.one_apply]

lemma E_complete : (∑ u : Local R, (E R u).conjTranspose * E R u) = 1 := by
  simpa only [E,Matrix.conjTranspose_conjTranspose] using insertion_complete R

lemma partialTrace_kraus (ρ : Matrix (Bits n) (Bits n) ℂ) :
    partialTrace R ρ = ∑ u : Local R, E R u * ρ * (E R u).conjTranspose := by
  classical
  ext v w
  simp [partialTrace,Matrix.sum_apply,Matrix.mul_apply,E,V,Matrix.conjTranspose_apply,
    ite_mul,mul_ite]

lemma matrixEquiv_apply (A : CSSErrorSectors.Op (n:=n)) (x y : Bits n) :
    CSSErrorSectors.matrixEquiv A x y = A (EuclideanSpace.basisFun (Bits n) ℂ y) x := by
  simp only [CSSErrorSectors.matrixEquiv,LinearMap.toMatrixOrthonormal_apply_apply,
    EuclideanSpace.basisFun_inner]

@[simp] lemma basisFun_apply (x y : Bits n) :
    EuclideanSpace.basisFun (Bits n) ℂ y x = if x=y then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

end
end ActualErasureTwirl