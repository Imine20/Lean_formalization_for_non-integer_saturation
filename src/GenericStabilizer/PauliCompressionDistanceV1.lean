import GenericStabilizer.PauliTraceDimensionV1
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
SOURCE_NOT_COMPILED. Actual mixed-Pauli compression on the full physical fixed
space, followed by a WithTop ordinary distance. No compression, dimension,
nonzero-code, correctability, decoder or distance conclusion is an input.
The empty logical sector has distance top, including k=0 and n=0. This does not
reinterpret the historical CSS natural-valued empty minimum zero.
-/
namespace GenericStabilizer
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
variable {n : ℕ}

private theorem sign_neg_of_ne (a b : F2) (h : a ≠ b) : sign a = -sign b := by
  have hcases (x : F2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · exact False.elim (h rfl)
  · simp only [sign_zero, sign_one, neg_neg]
  · simp only [sign_zero, sign_one]
  · exact False.elim (h rfl)

/-- Literal mixed-XZ commutation, without choosing an unsigned stabilizer. -/
theorem P_commute_of_symplectic_zero (p q : Pauli n)
    (h : symplectic p q = 0) : P p.1 p.2 * P q.1 q.2 = P q.1 q.2 * P p.1 p.2 := by
  have hd : dot p.1 q.2 = dot p.2 q.1 := by
    apply sub_eq_zero.mp
    simpa only [symplectic, dot, Finset.sum_sub_distrib] using h
  change (P p.1 p.2).comp (P q.1 q.2) = (P q.1 q.2).comp (P p.1 p.2)
  rw [P_mul, P_mul, dot_comm q.2 p.1, hd, add_comm p.1 q.1, add_comm p.2 q.2]

/-- Literal mixed-XZ anticommutation; phases remain in the actual operators. -/
theorem P_anticommute_of_symplectic_ne_zero (p q : Pauli n)
    (h : symplectic p q ≠ 0) : P p.1 p.2 * P q.1 q.2 = -(P q.1 q.2 * P p.1 p.2) := by
  have hd : dot p.2 q.1 ≠ dot q.2 p.1 := by
    intro he
    apply h
    have he' : dot p.1 q.2 = dot p.2 q.1 := (dot_comm q.2 p.1).symm.trans he.symm
    simpa only [symplectic, dot, Finset.sum_sub_distrib] using sub_eq_zero.mpr he'
  change (P p.1 p.2).comp (P q.1 q.2) = -((P q.1 q.2).comp (P p.1 p.2))
  rw [P_mul, P_mul, add_comm p.1 q.1, add_comm p.2 q.2,
    sign_neg_of_ne _ _ hd, neg_smul]

private theorem trace_P_zero_of_ne_zero (p : Pauli n) (hp : p ≠ 0) :
    LinearMap.trace ℂ (Hilbert n) (P p.1 p.2) = 0 := by
  rw [trace_P]
  by_cases ha : p.1 = 0
  · by_cases hb : p.2 = 0
    · exact False.elim (hp (Prod.ext ha hb))
    · simp only [if_pos ha, if_neg hb]
  · simp only [if_neg ha]

private theorem pauliWeight_eq_zero_iff (p : Pauli n) : pauliWeight p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro h
    have he : Finset.univ.filter (nonidentityAt p) = ∅ := Finset.card_eq_zero.mp h
    have hz (i : Fin n) : p.1 i = 0 ∧ p.2 i = 0 := by
      have hn : ¬ nonidentityAt p i := by
        intro hi
        have hm : i ∈ Finset.univ.filter (nonidentityAt p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [he] at hm
        exact Finset.notMem_empty i hm
      simpa only [nonidentityAt, not_or, not_not] using hn
    exact Prod.ext (funext (fun i => (hz i).1)) (funext (fun i => (hz i).2))
  · rintro rfl
    simp [pauliWeight, nonidentityAt]

namespace CoherentPauliLift
variable {C : BinaryStabilizer n} (L : CoherentPauliLift C)

/-- The full-space physical sandwich, linear in an arbitrary complex operator. -/
def sandwich : Module.End ℂ (Hilbert n) →ₗ[ℂ] Module.End ℂ (Hilbert n) where
  toFun T := projector L * T * projector L
  map_add' T U := by simp only [mul_add, add_mul]
  map_smul' c T := by
    simp only [mul_smul_comm, smul_mul_assoc]
    rfl

private def scalarLine : Submodule ℂ (Module.End ℂ (Hilbert n)) :=
  LinearMap.range
    ({ toFun := fun c : ℂ => c • projector L
       map_add' := by intro c d; exact add_smul _ _ _
       map_smul' := by intro c d; exact mul_smul _ _ _ } :
      ℂ →ₗ[ℂ] Module.End ℂ (Hilbert n))

private theorem mem_scalarLine (T : Module.End ℂ (Hilbert n)) :
    T ∈ scalarLine L ↔ ∃ c : ℂ, T = c • projector L := by
  change (∃ c : ℂ, c • projector L = T) ↔ _
  simp only [eq_comm]

/-- Positive actual Hilbert dimension gives a nonzero trace; no premise supplies it. -/
theorem trace_projector_ne_zero : LinearMap.trace ℂ (Hilbert n) (projector L) ≠ 0 := by
  have hproj : LinearMap.IsProj (codeSpace L) (projector L) :=
    ⟨projector_mem L, fun f hf => projector_on_code L ⟨f, hf⟩⟩
  rw [hproj.trace, physical_dimension_pow L]
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))

theorem projector_ne_zero : projector L ≠ 0 := by
  intro h
  apply trace_projector_ne_zero L
  rw [h]
  exact (LinearMap.trace ℂ (Hilbert n)).map_zero

theorem P_mul_projector_ne_zero (p : Pauli n) : P p.1 p.2 * projector L ≠ 0 := by
  intro hz
  have h := congrArg (fun T : Module.End ℂ (Hilbert n) => star (P p.1 p.2) * T) hz
  change star (P p.1 p.2) * (P p.1 p.2 * projector L) =
    star (P p.1 p.2) * 0 at h
  rw [← mul_assoc, CSSErrorSectors.P_star_mul, one_mul, mul_zero] at h
  exact projector_ne_zero L h

private theorem P_mul_op_commute (p : Pauli n) (hp : p ∈ C.centralizer)
    (s : C.stabilizer) : P p.1 p.2 * L.op s = L.op s * P p.1 p.2 := by
  obtain ⟨k, hk⟩ := L.phased s
  rw [hk, mul_smul_comm, smul_mul_assoc,
    P_commute_of_symplectic_zero p s.val (hp s.val s.property)]

/-- The actual Pauli preserves the actual signed fixed space when its label centralizes. -/
theorem centralizer_preserves (p : Pauli n) (hp : p ∈ C.centralizer)
    (f : Hilbert n) (hf : f ∈ codeSpace L) : P p.1 p.2 f ∈ codeSpace L := by
  intro s
  have h := LinearMap.congr_fun (P_mul_op_commute L p hp s) f
  change P p.1 p.2 (L.op s f) = L.op s (P p.1 p.2 f) at h
  rw [hf s] at h
  exact h.symm

theorem centralizer_sandwich (p : Pauli n) (hp : p ∈ C.centralizer) :
    sandwich L (P p.1 p.2) = P p.1 p.2 * projector L := by
  apply LinearMap.ext
  intro f
  change projector L (P p.1 p.2 (projector L f)) = P p.1 p.2 (projector L f)
  exact projector_on_code L ⟨_, centralizer_preserves L p hp _ (projector_mem L f)⟩

/-- An anticommuting genuine signed stabilizer forces physical zero compression. -/
theorem noncentralizer_sandwich_zero (p : Pauli n) (hp : p ∉ C.centralizer) :
    sandwich L (P p.1 p.2) = 0 := by
  classical
  have hn : ¬ ∀ s ∈ C.stabilizer, symplectic p s = 0 := hp
  push_neg at hn
  obtain ⟨s, hs, hps⟩ := hn
  let t : C.stabilizer := ⟨s, hs⟩
  have hsp : symplectic s p ≠ 0 := by
    intro hzero
    exact hps ((symplectic_eq_zero_comm p s).mpr hzero)
  have ha : L.op t * P p.1 p.2 = -(P p.1 p.2 * L.op t) := by
    obtain ⟨k, hk⟩ := L.phased t
    rw [hk, smul_mul_assoc, mul_smul_comm,
      P_anticommute_of_symplectic_ne_zero s p hsp, smul_neg]
  have hleft : projector L * L.op t = projector L := by
    have h := congrArg star (op_mul_projector L t)
    simpa only [star_mul, projector_self, op_self] using h
  have he : sandwich L (P p.1 p.2) = -sandwich L (P p.1 p.2) := by
    calc
      sandwich L (P p.1 p.2) = (projector L * L.op t) * P p.1 p.2 * projector L := by
        change projector L * P p.1 p.2 * projector L = _
        rw [hleft]
      _ = projector L * (L.op t * P p.1 p.2) * projector L := by
        rw [mul_assoc (projector L) (L.op t) (P p.1 p.2)]
      _ = projector L * (-(P p.1 p.2 * L.op t)) * projector L := by rw [ha]
      _ = -(projector L * P p.1 p.2 * (L.op t * projector L)) := by
        simp only [mul_neg, neg_mul, mul_assoc]
      _ = -sandwich L (P p.1 p.2) := by
        change -(projector L * P p.1 p.2 * (L.op t * projector L)) =
          -(projector L * P p.1 p.2 * projector L)
        rw [op_mul_projector]
  apply LinearMap.ext
  intro f
  ext x
  have hx := congrArg (fun T : Module.End ℂ (Hilbert n) => T f x) he
  change sandwich L (P p.1 p.2) f x = -(sandwich L (P p.1 p.2) f x) at hx
  change sandwich L (P p.1 p.2) f x = 0
  linear_combination hx / 2

/-- No term in the real stabilizer average contributes trace outside S. -/
theorem trace_P_mul_projector_zero (p : Pauli n) (hp : p ∉ C.stabilizer) :
    LinearMap.trace ℂ (Hilbert n) (P p.1 p.2 * projector L) = 0 := by
  have hterm (s : C.stabilizer) :
      LinearMap.trace ℂ (Hilbert n) (P p.1 p.2 * L.op s) = 0 := by
    have hne : p + s.val ≠ 0 := by
      intro he
      have he' : p = -s.val := by
        simpa using congrArg (fun q : Pauli n => q - s.val) he
      exact hp (he'.symm ▸ C.stabilizer.neg_mem s.property)
    obtain ⟨k, hk⟩ := L.phased s
    rw [hk, mul_smul_comm]
    change LinearMap.trace ℂ (Hilbert n)
      (phase k • (P p.1 p.2).comp (P s.val.1 s.val.2)) = 0
    rw [P_mul, map_smul, map_smul]
    change phase k • (sign (dot p.2 s.val.1) •
      LinearMap.trace ℂ (Hilbert n) (P (p+s.val).1 (p+s.val).2)) = 0
    rw [trace_P_zero_of_ne_zero _ hne, smul_zero, smul_zero]
  calc
    LinearMap.trace ℂ (Hilbert n) (P p.1 p.2 * projector L) =
        (Fintype.card C.stabilizer : ℂ)⁻¹ •
          ∑ s : C.stabilizer, LinearMap.trace ℂ (Hilbert n) (P p.1 p.2 * L.op s) := by
      rw [← average_eq_projector L]
      simp only [average, mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
    _ = 0 := by simp only [hterm, Finset.sum_const_zero, smul_zero]

/-- A genuine normalizer label outside S is physically nonscalar, not an assumed logical witness. -/
theorem logical_sandwich_nonscalar (p : Pauli n) (hp : C.Logical p) :
    ¬ ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L := by
  rintro ⟨c, hc⟩
  rw [centralizer_sandwich L p hp.1] at hc
  have ht : c * LinearMap.trace ℂ (Hilbert n) (projector L) = 0 := by
    calc
      c * LinearMap.trace ℂ (Hilbert n) (projector L) =
          LinearMap.trace ℂ (Hilbert n) (c • projector L) := by
            rw [(LinearMap.trace ℂ (Hilbert n)).map_smul, smul_eq_mul]
      _ = LinearMap.trace ℂ (Hilbert n) (P p.1 p.2 * projector L) :=
        congrArg (LinearMap.trace ℂ (Hilbert n)) hc.symm
      _ = 0 := trace_P_mul_projector_zero L p hp.2
  have hc0 : c = 0 := (mul_eq_zero.mp ht).resolve_right (trace_projector_ne_zero L)
  exact P_mul_projector_ne_zero L p (by simpa only [hc0, zero_smul] using hc)

/-- Labels in S act by their derived phase on the actual code. -/
theorem stabilizer_sandwich_scalar (p : Pauli n) (hp : p ∈ C.stabilizer) :
    ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L := by
  let s : C.stabilizer := ⟨p, hp⟩
  obtain ⟨k, hk⟩ := L.phased s
  have hs : phase k • (P p.1 p.2 * projector L) = projector L := by
    simpa only [hk, smul_mul_assoc] using op_mul_projector L s
  have he : P p.1 p.2 * projector L = (phase k)⁻¹ • projector L := by
    calc
      P p.1 p.2 * projector L = (phase k)⁻¹ • (phase k • (P p.1 p.2 * projector L)) := by
        rw [smul_smul, inv_mul_cancel₀ (phase_ne_zero k), one_smul]
      _ = (phase k)⁻¹ • projector L := congrArg (fun T => (phase k)⁻¹ • T) hs
  refine ⟨(phase k)⁻¹, ?_⟩
  change projector L * P p.1 p.2 * projector L = _
  rw [mul_assoc, he, mul_smul_comm, projector_sq]

/-- Exact mixed-Pauli scalar criterion on the original physical Hilbert space. -/
theorem pauli_sandwich_scalar_iff (p : Pauli n) :
    (∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L) ↔ ¬ C.Logical p := by
  constructor
  · intro h hp
    exact logical_sandwich_nonscalar L p hp h
  · intro h
    by_cases hc : p ∈ C.centralizer
    · have hs : p ∈ C.stabilizer := by
        by_contra hn
        exact h ⟨hc, hn⟩
      exact stabilizer_sandwich_scalar L p hs
    · exact ⟨0, by rw [noncentralizer_sandwich_zero L p hc, zero_smul]⟩

/-- Fourier expansion is operator-generic even though its old namespace is CSSHilbert. -/
theorem all_local_sandwich_scalar_iff_pauli (R : Finset (Fin n)) :
    (∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, sandwich L T = c • projector L) ↔
    (∀ p : Pauli n, Supported p R →
      ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L) := by
  classical
  constructor
  · intro h p hp
    exact h (P p.1 p.2) ((pauli_supported_iff _ _ _).mpr hp)
  · intro h T hT
    rw [← mem_scalarLine]
    rw [local_pauli_expansion T R hT, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_sum]
    apply Submodule.sum_mem
    intro b _
    split_ifs with hp
    · rw [map_smul]
      apply Submodule.smul_mem
      exact (mem_scalarLine _ _).mpr (h (a,b) hp)
    · rw [(sandwich L).map_zero]
      exact (scalarLine L).zero_mem

/-- Algebraic local correctability is actual scalar compression of every local operator. -/
theorem correctable_iff_all_local_sandwich_scalar (R : Finset (Fin n)) :
    C.Correctable R ↔ ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, sandwich L T = c • projector L := by
  rw [all_local_sandwich_scalar_iff_pauli, BinaryStabilizer.correctable_iff_no_logical]
  simp only [pauli_sandwich_scalar_iff]

/-- Distance lower bounds use exactly nonscalar physical mixed-Pauli sandwiches. -/
theorem distanceAtLeast_iff_detectable (d : ℕ) :
    C.DistanceAtLeast d ↔ ∀ p : Pauli n, pauliWeight p < d →
      ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L := by
  constructor
  · intro hd p hp
    apply (pauli_sandwich_scalar_iff L p).mpr
    intro hl
    exact (Nat.not_le_of_lt hp) (hd p hl)
  · intro hd p hp
    by_contra hn
    have hs := hd p (Nat.lt_of_not_ge hn)
    exact logical_sandwich_nonscalar L p hp hs

/-- The infimum is in WithTop Nat; absence of physical logical operators means top. -/
def ordinaryDistance : WithTop ℕ :=
  sInf {w : WithTop ℕ | ∃ p : Pauli n,
    (¬ ∃ c : ℂ, sandwich L (P p.1 p.2) = c • projector L) ∧
      (pauliWeight p : WithTop ℕ) = w}

theorem ordinaryDistance_eq_binary : ordinaryDistance L =
    sInf {w : WithTop ℕ | ∃ p : Pauli n, C.Logical p ∧ (pauliWeight p : WithTop ℕ) = w} := by
  unfold ordinaryDistance
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, pauli_sandwich_scalar_iff, not_not]

theorem ordinaryDistance_eq_top_iff : ordinaryDistance L = ⊤ ↔ ¬ C.HasLogical := by
  rw [ordinaryDistance_eq_binary]
  constructor
  · intro ht hlog
    obtain ⟨p, hp⟩ := hlog
    have hle : sInf {w : WithTop ℕ | ∃ q : Pauli n, C.Logical q ∧
        (pauliWeight q : WithTop ℕ) = w} ≤ (pauliWeight p : WithTop ℕ) :=
      sInf_le ⟨p, hp, rfl⟩
    rw [ht] at hle
    exact (not_le_of_gt (WithTop.coe_lt_top (pauliWeight p))) hle
  · intro hn
    have he : {w : WithTop ℕ | ∃ p : Pauli n, C.Logical p ∧
        (pauliWeight p : WithTop ℕ) = w} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, _⟩
      exact hn ⟨p, hp⟩
    rw [he, WithTop.sInf_empty]

/-- In particular maximal isotropic (k=0) is not assigned paper-positive Nat distance zero. -/
theorem ordinaryDistance_eq_top_iff_encodedQubits_zero :
    ordinaryDistance L = ⊤ ↔ C.encodedQubits = 0 := by
  rw [ordinaryDistance_eq_top_iff, ← C.encodedQubits_pos_iff_hasLogical]
  omega

/-- Positive k has a genuine attained positive minimum of actual nonscalar Pauli weight. -/
theorem ordinaryDistance_attained_of_encodedQubits_pos (hk : 0 < C.encodedQubits) :
    ∃ p : Pauli n, C.Logical p ∧ ordinaryDistance L = (pauliWeight p : WithTop ℕ) ∧
      0 < pauliWeight p ∧ ∀ q : Pauli n, C.Logical q → pauliWeight p ≤ pauliWeight q := by
  let W : Set ℕ := {w | ∃ p : Pauli n, C.Logical p ∧ pauliWeight p = w}
  have hW : W.Nonempty := by
    obtain ⟨p, hp⟩ := C.hasLogical_of_encodedQubits_pos hk
    exact ⟨pauliWeight p, p, hp, rfl⟩
  obtain ⟨p, hp, he⟩ := Nat.sInf_mem hW
  have hmin (q : Pauli n) (hq : C.Logical q) : pauliWeight p ≤ pauliWeight q := by
    rw [he]
    exact Nat.sInf_le ⟨q, hq, rfl⟩
  refine ⟨p, hp, ?_, ?_, hmin⟩
  · rw [ordinaryDistance_eq_binary]
    apply le_antisymm
    · exact sInf_le ⟨p, hp, rfl⟩
    · apply le_sInf
      rintro w ⟨q, hq, rfl⟩
      exact WithTop.coe_le_coe.mpr (hmin q hq)
  · apply Nat.pos_of_ne_zero
    intro hz
    have hp0 := (pauliWeight_eq_zero_iff p).mp hz
    apply hp.2
    simpa only [hp0] using C.stabilizer.zero_mem

end CoherentPauliLift

/-- The conclusion is for any actual physical H, not only an externally supplied lift. -/
theorem PhysicalPauliSubgroup.correctable_iff_all_local_sandwich_scalar
    (H : PhysicalPauliSubgroup n) (R : Finset (Fin n)) :
    H.binaryCode.Correctable R ↔ ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, CoherentPauliLift.sandwich H.coherentLift T =
        c • CoherentPauliLift.projector H.coherentLift :=
  CoherentPauliLift.correctable_iff_all_local_sandwich_scalar H.coherentLift R

/-- Empty ambient qubit set is treated explicitly and has no finite logical distance. -/
theorem PhysicalPauliSubgroup.ordinaryDistance_zero_qubits (H : PhysicalPauliSubgroup 0) :
    CoherentPauliLift.ordinaryDistance H.coherentLift = ⊤ := by
  apply (CoherentPauliLift.ordinaryDistance_eq_top_iff_encodedQubits_zero H.coherentLift).mpr
  exact Nat.eq_zero_of_le_zero H.binaryCode.encodedQubits_le

end
end GenericStabilizer