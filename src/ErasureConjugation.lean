import ErasureTrace

namespace ActualErasureTwirl
open CSSHilbert ErasureOperators20261016
open scoped BigOperators
noncomputable section
variable {n : ℕ} (R : Finset (Fin n))

lemma join_eq_iff (u : Local R) (v : Complement R) (x : Bits n) :
    join R u v = x ↔ restrict R x=u ∧ outside R x=v := by
  rw [eq_comm,split_eq_iff]

lemma V_apply_split (t : Local R) (x : Bits n) (v : Complement R) :
    V R t x v = if restrict R x=t then (if outside R x=v then 1 else 0) else 0 := by
  classical
  simp only [V,split_eq_iff]
  by_cases h : restrict R x=t <;> simp [h]

/-- Rectangular error products are the actual embedded local computational
matrix units, on the unchanged full computational Hilbert space. -/
lemma E_star_mul_E (u v : Local R) :
    (E R u).conjTranspose * E R v =
      CSSErrorSectors.matrixEquiv (embed R (matrixUnit u v)) := by
  classical
  ext x y
  rw [matrixEquiv_apply]
  simp only [embed_matrixUnit,basisFun_apply]
  by_cases hx : restrict R x=u <;> by_cases hy : restrict R y=v <;>
    simp [E,Matrix.mul_apply,Matrix.conjTranspose_apply,V_apply_split,
      hx,hy,split_eq_iff,eq_comm]

lemma reinsert_one_apply (t : Local R) (τ : Matrix (Complement R) (Complement R) ℂ)
    (x y : Bits n) :
    (V R t * τ * (V R t).conjTranspose) x y =
      if restrict R x=t then (if restrict R y=t then τ (outside R x) (outside R y) else 0) else 0 := by
  classical
  by_cases hx : restrict R x=t <;> by_cases hy : restrict R y=t <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,V_apply_split,hx,hy]

lemma reinsert_sum_apply (τ : Matrix (Complement R) (Complement R) ℂ) (x y : Bits n) :
    (∑ t : Local R, V R t * τ * (V R t).conjTranspose) x y =
      if restrict R x=restrict R y then τ (outside R x) (outside R y) else 0 := by
  classical
  simp only [Matrix.sum_apply,reinsert_one_apply]
  simp [eq_comm]

/-- Exact signed Pauli matrix entries in the same star-algebra equivalence used
by CSSPauliRecovery. The XZ phase convention is retained. -/
lemma U_apply (a b : Local R) (x y : Bits n) :
    U R a b x y = if y=x+extendBits R a then sign (pairing b (restrict R x+a)) else 0 := by
  classical
  rw [U,matrixEquiv_apply]
  have hr : restrict R (extendBits R a)=a := restrict_join R a 0
  simp only [P_apply,dot_extend,restrict_add,hr,basisFun_apply]
  by_cases h : x+extendBits R a=y
  · rw [h]
    simp
  · have h' : y ≠ x+extendBits R a := Ne.symm h
    simp only [h,h',ite_false,mul_zero]

lemma conjugate_sign_delta (p : Prop) [Decidable p] (t : ZMod 2) :
    (starRingEnd ℂ) (if p then sign t else 0) = if p then sign t else 0 := by
  have h : (starRingEnd ℂ) (sign t)=sign t := CSSHilbert.conj_sign t
  split_ifs <;> simp [h]

lemma conjugate_apply (a b : Local R) (ρ : Matrix (Bits n) (Bits n) ℂ) (x y : Bits n) :
    (U R a b * ρ * (U R a b).conjTranspose) x y =
      (sign (pairing b (restrict R x+a))*sign (pairing b (restrict R y+a)))*
        ρ (x+extendBits R a) (y+extendBits R a) := by
  classical
  simp [Matrix.mul_apply,U_apply,Matrix.conjTranspose_apply,conjugate_sign_delta]
  ring

end
end ActualErasureTwirl