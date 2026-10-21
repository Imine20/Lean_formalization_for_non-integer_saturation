import Bridge.Faithful
import CSSSectorOperators
import FractionalDimension.CorrectableDimension

/-!
SOURCE_NOT_COMPILED. First actual generic non-CSS physical bridge lemmas.
The data below are a literal coherent signed Pauli representation of the full
binary stabilizer space. No rank, compression, distance or decoder conclusion
is an input. Extraction from every genuine physical stabilizer subgroup and
the final generic dimension/operational theorems remain separate obligations.
-/
namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- A nonzero global phase does not change the binary Pauli label. -/
theorem phased_pauli_unique (a b c d : Bits n) (z w : ℂ) (hz : z ≠ 0)
    (h : z • P a b = w • P c d) : a = c ∧ b = d ∧ z = w := by
  have hac : a = c := by
    by_contra hn
    let f : Hilbert n := WithLp.toLp 2 (fun x => if x = a then (1 : ℂ) else 0)
    have he := congrArg (fun T : Module.End ℂ (Hilbert n) => T f 0) h
    change z * (sign (dot b (0+a)) * (if 0+a=a then 1 else 0)) =
      w * (sign (dot d (0+c)) * (if 0+c=a then 1 else 0)) at he
    simp only [zero_add, if_true, if_neg (Ne.symm hn), mul_one, mul_zero] at he
    exact (mul_ne_zero hz (sign_ne_zero _)) he
  subst c
  have hzw : z = w := by
    let f : Hilbert n := WithLp.toLp 2 (fun _ => (1 : ℂ))
    have he := congrArg (fun T : Module.End ℂ (Hilbert n) => T f (-a)) h
    change z * (sign (dot b (-a+a)) * 1) = w * (sign (dot d (-a+a)) * 1) at he
    rw [neg_add_cancel] at he
    simpa [dot, sign] using he
  subst w
  have hbd : b = d := by
    have hd : ∀ x, dot b x = dot d x := by
      intro x
      have he := congrArg (fun T : Module.End ℂ (Hilbert n) =>
        T (WithLp.toLp 2 (fun _ => (1 : ℂ))) (x-a)) h
      change z * (sign (dot b (x-a+a)) * 1) = z * (sign (dot d (x-a+a)) * 1) at he
      simp only [sub_add_cancel, mul_one] at he
      exact sign_injective (mul_left_cancel₀ hz he)
    apply sub_eq_zero.mp
    apply dot_separates
    intro x
    have he : dot (b-d) x = dot b x - dot d x := by
      simp [dot, sub_mul, Finset.sum_sub_distrib]
    rw [he, hd x, sub_self]
  exact ⟨rfl, hbd, rfl⟩

theorem phased_pauli_label_unique (p q : Pauli n) (z w : ℂ) (hz : z ≠ 0)
    (h : z • P p.1 p.2 = w • P q.1 q.2) : p = q ∧ z = w := by
  obtain ⟨ha, hb, hc⟩ := phased_pauli_unique p.1 p.2 q.1 q.2 z w hz h
  exact ⟨Prod.ext ha hb, hc⟩

def phase (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

theorem phase_ne_zero (k : Fin 4) : phase k ≠ 0 := by
  exact pow_ne_zero _ (by norm_num : Complex.I ≠ 0)

/-- Definition data for a genuine coherent signed Pauli lift of the ENTIRE S.
In particular, this is stronger than choosing unphased mixed XZ words separately:
the group law is literal, and no desired physical theorem is a field. -/
structure CoherentPauliLift (C : BinaryStabilizer n) where
  op : C.stabilizer → Module.End ℂ (Hilbert n)
  map_zero : op 0 = 1
  map_add : ∀ s t, op (s+t) = op s * op t
  phased : ∀ s, ∃ k : Fin 4, op s = phase k • P s.val.1 s.val.2

namespace CoherentPauliLift
variable {C : BinaryStabilizer n} (L : CoherentPauliLift C)

theorem op_injective : Function.Injective L.op := by
  intro s t h
  obtain ⟨k, hk⟩ := L.phased s
  obtain ⟨j, hj⟩ := L.phased t
  have he : phase k • P s.val.1 s.val.2 = phase j • P t.val.1 t.val.2 :=
    hk.symm.trans (h.trans hj)
  exact Subtype.ext (phased_pauli_label_unique s.val t.val (phase k) (phase j)
    (phase_ne_zero k) he).1

theorem op_mul_self (s : C.stabilizer) : L.op s * L.op s = 1 := by
  have hs : s+s = 0 := by
    apply Subtype.ext
    exact Prod.ext (bits_add_self s.val.1) (bits_add_self s.val.2)
  rw [← L.map_add, hs, L.map_zero]

theorem op_commute (s t : C.stabilizer) : L.op s * L.op t = L.op t * L.op s := by
  rw [← L.map_add, add_comm s t, L.map_add]

/-- The coherent full-label lift cannot contain negative identity. -/
theorem op_ne_neg_identity (s : C.stabilizer) : L.op s ≠ -1 := by
  intro h
  obtain ⟨k, hk⟩ := L.phased s
  have he : phase k • P s.val.1 s.val.2 = (-1 : ℂ) • P (0 : Bits n) 0 := by
    simpa [P, Module.End.one_eq_id] using hk.symm.trans h
  have hs : s = 0 := Subtype.ext
    (phased_pauli_label_unique s.val (0 : Pauli n) (phase k) (-1) (phase_ne_zero k) he).1
  rw [hs, L.map_zero] at h
  have hc := congrArg (fun T : Module.End ℂ (Hilbert n) =>
    T (WithLp.toLp 2 (fun _ => (1 : ℂ))) 0) h
  change (1 : ℂ) = -1 at hc
  norm_num at hc

/-- The actual common positive-one eigenspace of the coherent signed operators. -/
def codeSpace : Submodule ℂ (Hilbert n) where
  carrier := {f | ∀ s, L.op s f = f}
  zero_mem' := by intro s; exact (L.op s).map_zero
  add_mem' := by intro f g hf hg s; rw [(L.op s).map_add, hf s, hg s]
  smul_mem' := by intro z f hf s; rw [(L.op s).map_smul, hf s]

/-- A genuine orthogonal projector, derived from that actual common eigenspace. -/
def projector : Module.End ℂ (Hilbert n) := (codeSpace L).starProjection.toLinearMap

@[simp] theorem projector_self : star (projector L) = projector L :=
  (codeSpace L).starProjection_isSymmetric.adjoint_eq

@[simp] theorem projector_sq : projector L * projector L = projector L := by
  apply LinearMap.ext
  intro f
  exact (codeSpace L).starProjection_mem_subspace_eq_self
    ((codeSpace L).orthogonalProjection f)

theorem projector_mem (f : Hilbert n) : projector L f ∈ codeSpace L :=
  (codeSpace L).starProjection_apply_mem f

theorem projector_on_code (f : codeSpace L) : projector L f = f :=
  (codeSpace L).starProjection_mem_subspace_eq_self f

/-- Every actual signed stabilizer fixes the whole projector range. -/
theorem op_mul_projector (s : C.stabilizer) : L.op s * projector L = projector L := by
  apply LinearMap.ext
  intro f
  exact (projector_mem L f) s

/-- The index type is finite because it is a subtype of the finite binary Pauli space. -/
noncomputable instance stabilizerFintype (D : BinaryStabilizer n) :
    Fintype D.stabilizer := Fintype.ofFinite _

/-- The literal normalized finite average of ALL signed stabilizer operators. -/
def average : Module.End ℂ (Hilbert n) :=
  ((Fintype.card C.stabilizer : ℂ)⁻¹) • ∑ s : C.stabilizer, L.op s

theorem op_mul_average (s : C.stabilizer) : L.op s * average L = average L := by
  classical
  unfold average
  rw [mul_smul_comm]
  congr 1
  let e : C.stabilizer ≃ C.stabilizer :=
    { toFun := fun t => s+t
      invFun := fun t => -s+t
      left_inv := by intro t; simp only [← add_assoc, neg_add_cancel, zero_add]
      right_inv := by intro t; simp only [← add_assoc, add_neg_cancel, zero_add] }
  calc
    L.op s * ∑ t : C.stabilizer, L.op t = ∑ t : C.stabilizer, L.op (s+t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact (L.map_add s t).symm
    _ = ∑ t : C.stabilizer, L.op t := Equiv.sum_comp e L.op

theorem average_mem (f : Hilbert n) : average L f ∈ codeSpace L := by
  intro s
  exact LinearMap.congr_fun (op_mul_average L s) f

theorem average_on_code (f : codeSpace L) : average L f = f := by
  classical
  have hcard : (Fintype.card C.stabilizer : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card C.stabilizer : ℂ)⁻¹) •
    (∑ s : C.stabilizer, L.op s) (f : Hilbert n) = (f : Hilbert n)
  rw [LinearMap.sum_apply]
  have hf (s : C.stabilizer) : L.op s (f : Hilbert n) = (f : Hilbert n) :=
    f.property s
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

@[simp] theorem average_sq : average L * average L = average L := by
  apply LinearMap.ext
  intro f
  exact average_on_code L ⟨average L f, average_mem L f⟩

theorem phase_star_mul (k : Fin 4) : star (phase k) * phase k = 1 := by
  fin_cases k <;> norm_num [phase, pow_succ, Complex.I_sq]

theorem op_inner (s : C.stabilizer) (f g : Hilbert n) :
    inner ℂ (L.op s f) (L.op s g) = inner ℂ f g := by
  obtain ⟨k, hk⟩ := L.phased s
  rw [hk]
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, P_inner]
  rw [← mul_assoc, mul_comm (phase k) ((starRingEnd ℂ) (phase k))]
  change (star (phase k) * phase k) * inner ℂ f g = inner ℂ f g
  rw [phase_star_mul, one_mul]

@[simp] theorem op_self (s : C.stabilizer) : star (L.op s) = L.op s := by
  apply LinearMap.IsSymmetric.adjoint_eq
  intro f g
  have h := op_inner L s f (L.op s g)
  have he : L.op s (L.op s g) = g := LinearMap.congr_fun (op_mul_self L s) g
  rw [he] at h
  exact h

@[simp] theorem average_self : star (average L) = average L := by
  classical
  simp [average]

/-- The group average really is the orthogonal projector of the physical fixed space. -/
theorem average_eq_projector : average L = projector L := by
  have hleft : average L * projector L = projector L := by
    apply LinearMap.ext
    intro f
    exact average_on_code L ⟨projector L f, projector_mem L f⟩
  have hright : projector L * average L = average L := by
    apply LinearMap.ext
    intro f
    exact projector_on_code L ⟨average L f, average_mem L f⟩
  have hstar := congrArg star hleft
  rw [star_mul, average_self, projector_self] at hstar
  exact hright.symm.trans hstar

theorem average_range_eq : LinearMap.range (average L) = codeSpace L := by
  apply le_antisymm
  · rintro f ⟨g, rfl⟩
    exact average_mem L g
  · intro f hf
    exact ⟨f, average_on_code L ⟨f, hf⟩⟩

end CoherentPauliLift
end
end GenericStabilizer
