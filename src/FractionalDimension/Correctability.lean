import FractionalDimension.Stabilizer
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic correctability for arbitrary binary stabilizer presentations

Correctable means that every centralizing Pauli supported in the region
already belongs to the full stabilizer. No generating-row independence,
weight, locality, or participation bound is assumed.
-/

namespace FractionalDimension

variable {n : ℕ}

theorem symplectic_add_left (p q r : Pauli n) :
    symplectic (p + q) r = symplectic p r + symplectic q r := by
  unfold symplectic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (p.1 i + q.1 i) * r.2 i - (p.2 i + q.2 i) * r.1 i = _
  ring

theorem symplectic_add_right (p q r : Pauli n) :
    symplectic p (q + r) = symplectic p q + symplectic p r := by
  unfold symplectic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change p.1 i * (q.2 i + r.2 i) - p.2 i * (q.1 i + r.1 i) = _
  ring

theorem symplectic_smul_left (a : F2) (p q : Pauli n) :
    symplectic (a • p) q = a • symplectic p q := by
  unfold symplectic
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a * p.1 i) * q.2 i - (a * p.2 i) * q.1 i =
    a * (p.1 i * q.2 i - p.2 i * q.1 i)
  ring

theorem symplectic_smul_right (a : F2) (p q : Pauli n) :
    symplectic p (a • q) = a • symplectic p q := by
  unfold symplectic
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change p.1 i * (a * q.2 i) - p.2 i * (a * q.1 i) =
    a * (p.1 i * q.2 i - p.2 i * q.1 i)
  ring

@[simp] theorem symplectic_zero_left (p : Pauli n) : symplectic 0 p = 0 := by
  simp [symplectic]

@[simp] theorem symplectic_zero_right (p : Pauli n) : symplectic p 0 = 0 := by
  simp [symplectic]

/-- The concrete coordinate pairing, packaged as a genuinely proved bilinear form. -/
def symplecticBilin (n : ℕ) : LinearMap.BilinForm F2 (Pauli n) :=
  LinearMap.mk₂ F2 symplectic symplectic_add_left symplectic_smul_left
    symplectic_add_right symplectic_smul_right

@[simp] theorem symplecticBilin_apply (p q : Pauli n) :
    symplecticBilin n p q = symplectic p q := rfl

theorem symplecticBilin_isAlt (n : ℕ) : (symplecticBilin n).IsAlt :=
  fun p => symplectic_self p

theorem symplecticBilin_isRefl (n : ℕ) : (symplecticBilin n).IsRefl :=
  (symplecticBilin_isAlt n).isRefl

theorem symplectic_eq_zero_comm (p q : Pauli n) :
    symplectic p q = 0 ↔ symplectic q p = 0 := by
  constructor
  · exact symplecticBilin_isRefl n p q
  · exact symplecticBilin_isRefl n q p

theorem symplectic_single_z (p : Pauli n) (i : Fin n) :
    symplectic p (0, Pi.single i 1) = p.1 i := by
  classical
  simp [symplectic, Pi.single_apply, mul_ite]

theorem symplectic_single_x (p : Pauli n) (i : Fin n) :
    symplectic p (Pi.single i 1, 0) = -p.2 i := by
  classical
  simp [symplectic, Pi.single_apply, mul_ite]

/-- Every coordinate is detected by a one-site probe; there is no radical. -/
theorem symplecticBilin_nondegenerate (n : ℕ) : (symplecticBilin n).Nondegenerate := by
  have hleft : ∀ p : Pauli n, (∀ q, symplecticBilin n p q = 0) → p = 0 := by
    intro p hp
    apply Prod.ext
    · funext i
      change p.1 i = 0
      have h := hp (0, Pi.single i 1)
      simpa only [symplecticBilin_apply, symplectic_single_z] using h
    · funext i
      change p.2 i = 0
      have h := hp (Pi.single i 1, 0)
      simpa only [symplecticBilin_apply, symplectic_single_x, neg_eq_zero] using h
  constructor
  · exact hleft
  · intro p hp
    apply hleft p
    intro q
    exact (symplectic_eq_zero_comm p q).mpr (hp q)

/-- Both Pauli coordinates vanish outside the specified region. -/
def Supported (p : Pauli n) (U : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ U → p.1 i = 0 ∧ p.2 i = 0

theorem supported_mono {p : Pauli n} {U V : Finset (Fin n)}
    (hUV : U ⊆ V) (hp : Supported p U) : Supported p V :=
  fun i hi => hp i (fun h => hi (hUV h))

@[simp] theorem supported_zero (U : Finset (Fin n)) : Supported (0 : Pauli n) U := by
  intro i _
  exact ⟨rfl, rfl⟩

theorem supported_add {p q : Pauli n} {U : Finset (Fin n)}
    (hp : Supported p U) (hq : Supported q U) : Supported (p + q) U := by
  intro i hi
  rcases hp i hi with ⟨hpx, hpz⟩
  rcases hq i hi with ⟨hqx, hqz⟩
  constructor
  · change p.1 i + q.1 i = 0
    rw [hpx, hqx, zero_add]
  · change p.2 i + q.2 i = 0
    rw [hpz, hqz, zero_add]

theorem supported_smul (a : F2) {p : Pauli n} {U : Finset (Fin n)}
    (hp : Supported p U) : Supported (a • p) U := by
  intro i hi
  rcases hp i hi with ⟨hpx, hpz⟩
  constructor <;> change a * _ = 0
  · rw [hpx, mul_zero]
  · rw [hpz, mul_zero]

/-- The actual linear space of Paulis supported in U. -/
def supportSubmodule (U : Finset (Fin n)) : Submodule F2 (Pauli n) where
  carrier := {p | Supported p U}
  zero_mem' := supported_zero U
  add_mem' := supported_add
  smul_mem' := by
    intro a p hp
    exact supported_smul a hp

@[simp] theorem mem_supportSubmodule (p : Pauli n) (U : Finset (Fin n)) :
    p ∈ supportSubmodule U ↔ Supported p U := Iff.rfl

def restrictPauli (U : Finset (Fin n)) (p : Pauli n) : Pauli n :=
  (fun i => if i ∈ U then p.1 i else 0,
   fun i => if i ∈ U then p.2 i else 0)

theorem restrictPauli_supported (U : Finset (Fin n)) (p : Pauli n) :
    Supported (restrictPauli U p) U := by
  intro i hi
  simp [restrictPauli, hi]

theorem supported_nonidentity_mem {p : Pauli n} {U : Finset (Fin n)}
    (hp : Supported p U) {i : Fin n} (hi : nonidentityAt p i) : i ∈ U := by
  by_contra h
  rcases hp i h with ⟨hx, hz⟩
  rcases hi with hx' | hz'
  · exact hx' hx
  · exact hz' hz

theorem pauliWeight_le_card_of_supported {p : Pauli n} {U : Finset (Fin n)}
    (hp : Supported p U) : pauliWeight p ≤ U.card := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact supported_nonidentity_mem hp (Finset.mem_filter.mp hi).2

/-- Disjointly supported Paulis commute; this follows term by term. -/
theorem symplectic_eq_zero_of_disjoint_support {p q : Pauli n}
    {U V : Finset (Fin n)} (hUV : Disjoint U V)
    (hp : Supported p U) (hq : Supported q V) : symplectic p q = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ U
  · have hv : i ∉ V := fun hv => Finset.disjoint_left.mp hUV hi hv
    rcases hq i hv with ⟨hx, hz⟩
    simp [hx, hz]
  · rcases hp i hi with ⟨hx, hz⟩
    simp [hx, hz]

namespace BinaryStabilizer

/-- The full centralizer, proved closed under binary linear operations. -/
def centralizer (C : BinaryStabilizer n) : Submodule F2 (Pauli n) where
  carrier := {p | ∀ s ∈ C.stabilizer, symplectic p s = 0}
  zero_mem' := by intro s _; exact symplectic_zero_left s
  add_mem' := by
    intro p q hp hq s hs
    rw [symplectic_add_left, hp s hs, hq s hs, zero_add]
  smul_mem' := by
    intro a p hp s hs
    rw [symplectic_smul_left, hp s hs, smul_zero]

@[simp] theorem mem_centralizer (C : BinaryStabilizer n) (p : Pauli n) :
    p ∈ C.centralizer ↔ ∀ s ∈ C.stabilizer, symplectic p s = 0 := Iff.rfl

theorem stabilizer_le_centralizer (C : BinaryStabilizer n) :
    C.stabilizer ≤ C.centralizer := by
  intro p hp s hs
  exact C.isotropic p hp s hs

/-- Algebraic erasure correctability: there is no nontrivial supported logical. -/
def Correctable (C : BinaryStabilizer n) (U : Finset (Fin n)) : Prop :=
  ∀ p, Supported p U → p ∈ C.centralizer → p ∈ C.stabilizer

theorem correctable_iff_no_logical (C : BinaryStabilizer n) (U : Finset (Fin n)) :
    C.Correctable U ↔ ∀ p, Supported p U → ¬ C.Logical p := by
  constructor
  · intro h p hp hl
    exact hl.2 (h p hp hl.1)
  · intro h p hp hc
    by_contra hs
    exact h p hp ⟨hc, hs⟩

theorem Correctable.mono {C : BinaryStabilizer n} {U V : Finset (Fin n)}
    (hV : C.Correctable V) (hUV : U ⊆ V) : C.Correctable U :=
  fun p hp hc => hV p (supported_mono hUV hp) hc

/-- The ordinary-Pauli distance certificate proves every smaller region correctable. -/
theorem correctable_of_card_lt_distance (C : BinaryStabilizer n) (d : ℕ)
    (hd : C.DistanceAtLeast d) (U : Finset (Fin n)) (hU : U.card < d) :
    C.Correctable U := by
  rw [correctable_iff_no_logical]
  intro p hp hl
  exact (not_le_of_gt hU) ((hd p hl).trans (pauliWeight_le_card_of_supported hp))

theorem not_correctable_univ (C : BinaryStabilizer n) (hC : C.HasLogical) :
    ¬ C.Correctable Finset.univ := by
  rintro hc
  obtain ⟨p, hp⟩ := hC
  apply hp.2 (hc p ?_ hp.1)
  intro i hi
  exact (hi (Finset.mem_univ i)).elim

end BinaryStabilizer

namespace GeneratingPresentation

/-- Testing the named rows suffices to test the full stabilizer centralizer. -/
theorem mem_centralizer_iff_generators {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (p : Pauli n) :
    p ∈ C.centralizer ↔ ∀ j, symplectic p (P.generator j) = 0 := by
  constructor
  · intro hp j
    exact hp _ (P.generator_mem j)
  · intro hp s hs
    rw [← P.span_eq] at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      exact hp j
    | zero => exact symplectic_zero_right p
    | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
    | smul a s _ hs => rw [symplectic_smul_right, hs, smul_zero]

end GeneratingPresentation


/-- Restriction to two disjoint regions recovers a Pauli supported on their union. -/
theorem supported_eq_restrict_add {p : Pauli n} {U V : Finset (Fin n)}
    (hUV : Disjoint U V) (hp : Supported p (U ∪ V)) :
    p = restrictPauli U p + restrictPauli V p := by
  classical
  apply Prod.ext
  · funext i
    by_cases hu : i ∈ U
    · have hv : i ∉ V := fun hv => Finset.disjoint_left.mp hUV hu hv
      simp [restrictPauli, hu, hv]
    · by_cases hv : i ∈ V
      · simp [restrictPauli, hu, hv]
      · have h := (hp i (by simp [hu, hv])).1
        simp [restrictPauli, hu, hv, h]
  · funext i
    by_cases hu : i ∈ U
    · have hv : i ∉ V := fun hv => Finset.disjoint_left.mp hUV hu hv
      simp [restrictPauli, hu, hv]
    · by_cases hv : i ∈ V
      · simp [restrictPauli, hu, hv]
      · have h := (hp i (by simp [hu, hv])).2
        simp [restrictPauli, hu, hv, h]

theorem symplectic_restrict_eq_zero_of_no_support (U : Finset (Fin n))
    (p q : Pauli n) (hq : ∀ i ∈ U, ¬ nonidentityAt q i) :
    symplectic (restrictPauli U p) q = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ U
  · have hx : q.1 i = 0 := by
      by_contra h
      exact hq i hi (Or.inl h)
    have hz : q.2 i = 0 := by
      by_contra h
      exact hq i hi (Or.inr h)
    simp [hx, hz]
  · simp [restrictPauli, hi]

namespace GeneratingPresentation

/-- With no graph edges across U,V, restriction of a centralizer to U
remains a centralizer whenever the original Pauli is supported on U union V. -/
theorem restrict_mem_centralizer_of_separated {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U V : Finset (Fin n)}
    (hUV : Disjoint U V)
    (hsep : ∀ q ∈ U, ∀ r ∈ V, ¬ P.graph.Adj q r)
    {p : Pauli n} (hp : Supported p (U ∪ V)) (hc : p ∈ C.centralizer) :
    restrictPauli U p ∈ C.centralizer := by
  classical
  rw [P.mem_centralizer_iff_generators]
  intro j
  by_cases hU : ∃ q ∈ U, nonidentityAt (P.generator j) q
  · obtain ⟨q, hqU, hq⟩ := hU
    have hV : ∀ r ∈ V, ¬ nonidentityAt (P.generator j) r := by
      intro r hrV hr
      have hqr : q ≠ r := by
        intro heq
        subst r
        exact Finset.disjoint_left.mp hUV hqU hrV
      exact hsep q hqU r hrV ⟨hqr, j, hq, hr⟩
    have hzero := symplectic_restrict_eq_zero_of_no_support V p (P.generator j) hV
    have hcomm := hc _ (P.generator_mem j)
    rw [supported_eq_restrict_add hUV hp, symplectic_add_left, hzero, add_zero] at hcomm
    exact hcomm
  · apply symplectic_restrict_eq_zero_of_no_support
    intro q hqU hq
    exact hU ⟨q, hqU, hq⟩

/-- The genuine stabilizer union lemma for arbitrary redundant generating lists. -/
theorem correctable_union_of_separated {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U V : Finset (Fin n)}
    (hU : C.Correctable U) (hV : C.Correctable V)
    (hUV : Disjoint U V)
    (hsep : ∀ q ∈ U, ∀ r ∈ V, ¬ P.graph.Adj q r) :
    C.Correctable (U ∪ V) := by
  intro p hp hc
  have hcU := P.restrict_mem_centralizer_of_separated hUV hsep hp hc
  have hsep' : ∀ q ∈ V, ∀ r ∈ U, ¬ P.graph.Adj q r := by
    intro q hq r hr h
    exact hsep r hr q hq (P.graph.adj_symm h)
  have hp' : Supported p (V ∪ U) := by simpa [Finset.union_comm] using hp
  have hcV := P.restrict_mem_centralizer_of_separated hUV.symm hsep' hp' hc
  have hsU := hU _ (restrictPauli_supported U p) hcU
  have hsV := hV _ (restrictPauli_supported V p) hcV
  rw [supported_eq_restrict_add hUV hp]
  exact C.stabilizer.add_mem hsU hsV

end GeneratingPresentation


/-- Symplectic orthogonal complement, with the ambient concrete nondegenerate form. -/
def symplecticOrthogonal (S : Submodule F2 (Pauli n)) : Submodule F2 (Pauli n) :=
  (symplecticBilin n).orthogonal S

@[simp] theorem mem_symplecticOrthogonal (S : Submodule F2 (Pauli n)) (p : Pauli n) :
    p ∈ symplecticOrthogonal S ↔ ∀ s ∈ S, symplectic p s = 0 := by
  constructor
  · intro hp s hs
    exact (symplectic_eq_zero_comm s p).mp (hp s hs)
  · intro hp s hs
    exact (symplectic_eq_zero_comm p s).mp (hp s hs)

theorem symplecticOrthogonal_antitone {S T : Submodule F2 (Pauli n)}
    (h : S ≤ T) : symplecticOrthogonal T ≤ symplecticOrthogonal S :=
  (symplecticBilin n).orthogonal_le h

theorem symplecticOrthogonal_orthogonal (S : Submodule F2 (Pauli n)) :
    symplecticOrthogonal (symplecticOrthogonal S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal (B := symplecticBilin n)
    (symplecticBilin_nondegenerate n) (symplecticBilin_isRefl n) S

theorem symplecticOrthogonal_sup (S T : Submodule F2 (Pauli n)) :
    symplecticOrthogonal (S ⊔ T) =
      symplecticOrthogonal S ⊓ symplecticOrthogonal T := by
  ext p
  simp only [mem_symplecticOrthogonal, Submodule.mem_inf]
  constructor
  · intro hp
    exact ⟨fun s hs => hp s (Submodule.mem_sup_left hs),
      fun t ht => hp t (Submodule.mem_sup_right ht)⟩
  · rintro ⟨hS, hT⟩ s hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    rw [symplectic_add_right, hS u hu, hT v hv, zero_add]

theorem symplecticOrthogonal_inf (S T : Submodule F2 (Pauli n)) :
    symplecticOrthogonal (S ⊓ T) =
      symplecticOrthogonal S ⊔ symplecticOrthogonal T := by
  have h := symplecticOrthogonal_sup (symplecticOrthogonal S) (symplecticOrthogonal T)
  rw [symplecticOrthogonal_orthogonal, symplecticOrthogonal_orthogonal] at h
  rw [← h, symplecticOrthogonal_orthogonal]

theorem single_x_supported (U : Finset (Fin n)) (i : Fin n) (hi : i ∈ U) :
    Supported ((Pi.single i 1, 0) : Pauli n) U := by
  intro k hk
  have hki : k ≠ i := by
    intro h
    exact hk (h.symm ▸ hi)
  simp [hki]

theorem single_z_supported (U : Finset (Fin n)) (i : Fin n) (hi : i ∈ U) :
    Supported ((0, Pi.single i 1) : Pauli n) U := by
  intro k hk
  have hki : k ≠ i := by
    intro h
    exact hk (h.symm ▸ hi)
  simp [hki]

theorem symplecticOrthogonal_support (U : Finset (Fin n)) :
    symplecticOrthogonal (supportSubmodule U) = supportSubmodule Uᶜ := by
  classical
  ext p
  rw [mem_symplecticOrthogonal, mem_supportSubmodule]
  constructor
  · intro hp i hi
    have hiU : i ∈ U := by simpa using hi
    have hx := hp (0, Pi.single i 1) (single_z_supported U i hiU)
    have hz := hp (Pi.single i 1, 0) (single_x_supported U i hiU)
    exact ⟨by simpa only [symplectic_single_z] using hx,
      by simpa only [symplectic_single_x, neg_eq_zero] using hz⟩
  · intro hp q hq
    exact symplectic_eq_zero_of_disjoint_support (U := Uᶜ) (V := U) (by
      apply Finset.disjoint_left.mpr
      intro i hic hi
      exact Finset.mem_compl.mp hic hi) hp hq

namespace BinaryStabilizer

theorem centralizer_eq_orthogonal (C : BinaryStabilizer n) :
    C.centralizer = symplecticOrthogonal C.stabilizer := by
  ext p
  exact (mem_symplecticOrthogonal C.stabilizer p).symm

theorem orthogonal_centralizer (C : BinaryStabilizer n) :
    symplecticOrthogonal C.centralizer = C.stabilizer := by
  rw [centralizer_eq_orthogonal, symplecticOrthogonal_orthogonal]

theorem correctable_iff_inf_le (C : BinaryStabilizer n) (U : Finset (Fin n)) :
    C.Correctable U ↔ C.centralizer ⊓ supportSubmodule U ≤ C.stabilizer := by
  constructor
  · intro h p hp
    exact h p hp.2 hp.1
  · intro h p hp hc
    exact h ⟨hc, hp⟩

/-- The cleaning lemma is derived from finite-dimensional symplectic duality. -/
theorem clean_supported_complement {C : BinaryStabilizer n}
    {U : Finset (Fin n)} (hU : C.Correctable U)
    {p : Pauli n} (hp : p ∈ C.centralizer) :
    ∃ s ∈ C.stabilizer, Supported (p - s) Uᶜ := by
  have hle := symplecticOrthogonal_antitone ((correctable_iff_inf_le C U).mp hU)
  rw [← C.centralizer_eq_orthogonal, symplecticOrthogonal_inf,
    C.orthogonal_centralizer, symplecticOrthogonal_support] at hle
  obtain ⟨s, hs, b, hb, heq⟩ := Submodule.mem_sup.mp (hle hp)
  refine ⟨s, hs, ?_⟩
  rw [← heq, add_sub_cancel_left]
  exact hb

end BinaryStabilizer


theorem supported_sub {p q : Pauli n} {U : Finset (Fin n)}
    (hp : Supported p U) (hq : Supported q U) : Supported (p - q) U :=
  (supportSubmodule U).sub_mem hp hq

theorem supported_iff_nonidentity_mem (p : Pauli n) (U : Finset (Fin n)) :
    Supported p U ↔ ∀ i, nonidentityAt p i → i ∈ U := by
  constructor
  · intro hp i hi
    exact supported_nonidentity_mem hp hi
  · intro hp i hi
    constructor
    · by_contra h
      exact hi (hp i (Or.inl h))
    · by_contra h
      exact hi (hp i (Or.inr h))

namespace GeneratingPresentation

/-- Any named row meeting U is contained in U and its specified outer boundary T. -/
theorem generator_supported_union_boundary {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U T : Finset (Fin n)}
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → P.graph.Adj q r → r ∈ T)
    (j : Fin P.generatorCount) (hj : ∃ q ∈ U, nonidentityAt (P.generator j) q) :
    Supported (P.generator j) (U ∪ T) := by
  rw [supported_iff_nonidentity_mem]
  obtain ⟨q, hqU, hq⟩ := hj
  intro r hr
  by_cases hrU : r ∈ U
  · exact Finset.mem_union_left T hrU
  · have hqr : q ≠ r := by
      intro h
      exact hrU (h ▸ hqU)
    exact Finset.mem_union_right U (hboundary q hqU r hrU ⟨hqr, j, hq, hr⟩)

/-- Split a stabilizer into rows meeting U and a remainder vanishing on U.
The proof is span induction, so no independent-row assumption is introduced. -/
theorem localize_stabilizer {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U T : Finset (Fin n)}
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → P.graph.Adj q r → r ∈ T)
    (s : Pauli n) (hs : s ∈ C.stabilizer) :
    ∃ t ∈ C.stabilizer, Supported t (U ∪ T) ∧ Supported (s - t) Uᶜ := by
  classical
  rw [← P.span_eq] at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨j, rfl⟩ := hs
    by_cases hj : ∃ q ∈ U, nonidentityAt (P.generator j) q
    · refine ⟨P.generator j, P.generator_mem j,
        P.generator_supported_union_boundary hboundary j hj, ?_⟩
      simpa only [sub_self] using supported_zero (n := n) Uᶜ
    · refine ⟨0, C.stabilizer.zero_mem, supported_zero _, ?_⟩
      rw [sub_zero, supported_iff_nonidentity_mem]
      intro i hi
      apply Finset.mem_compl.mpr
      intro hiU
      exact hj ⟨i, hiU, hi⟩
  | zero =>
    refine ⟨0, C.stabilizer.zero_mem, supported_zero _, ?_⟩
    simpa only [sub_self] using supported_zero (n := n) Uᶜ
  | add s r _ _ hs hr =>
    obtain ⟨t, ht, htS, htR⟩ := hs
    obtain ⟨u, hu, huS, huR⟩ := hr
    refine ⟨t + u, C.stabilizer.add_mem ht hu, supported_add htS huS, ?_⟩
    simpa only [add_sub_add_comm] using supported_add htR huR
  | smul a s _ hs =>
    obtain ⟨t, ht, htS, htR⟩ := hs
    refine ⟨a • t, C.stabilizer.smul_mem a ht, supported_smul a htS, ?_⟩
    simpa only [smul_sub] using supported_smul a htR

/-- Cleaning can be performed using a stabilizer supported in U and its outer boundary. -/
theorem clean_locally {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U T : Finset (Fin n)}
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → P.graph.Adj q r → r ∈ T)
    (hU : C.Correctable U) {p : Pauli n} (hp : p ∈ C.centralizer) :
    ∃ t ∈ C.stabilizer, Supported t (U ∪ T) ∧ Supported (p - t) Uᶜ := by
  obtain ⟨s, hs, hsClean⟩ := BinaryStabilizer.clean_supported_complement hU hp
  obtain ⟨t, ht, htS, htR⟩ := P.localize_stabilizer hboundary s hs
  refine ⟨t, ht, htS, ?_⟩
  have h := supported_add hsClean htR
  simpa only [sub_add_sub_cancel] using h

/-- The expansion lemma for the actual graph of any complete generating list. -/
theorem correctable_union_of_boundary {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) {U T : Finset (Fin n)}
    (hU : C.Correctable U) (hT : C.Correctable T)
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → P.graph.Adj q r → r ∈ T) :
    C.Correctable (U ∪ T) := by
  classical
  intro p hp hc
  obtain ⟨t, ht, htS, htClean⟩ := P.clean_locally hboundary hU hc
  have hdiffUnion := supported_sub hp htS
  have hdiffT : Supported (p - t) T := by
    intro i hiT
    by_cases hiU : i ∈ U
    · exact htClean i (by simpa using hiU)
    · exact hdiffUnion i (by simp [hiU, hiT])
  have hdiffC : p - t ∈ C.centralizer :=
    C.centralizer.sub_mem hc (C.stabilizer_le_centralizer ht)
  have hdiffS := hT _ hdiffT hdiffC
  simpa only [sub_add_cancel] using C.stabilizer.add_mem hdiffS ht

end GeneratingPresentation

end FractionalDimension
