import FractionalDimension.SeedRank

/-! Exact encoded dimension and actual Tanner seed rank bounds. -/
namespace FractionalDimension.BinaryStabilizer

/-- The number of encoded qubits of an actual isotropic binary stabilizer space. -/
noncomputable def encodedQubits {n : ℕ} (C : BinaryStabilizer n) : ℕ :=
  n-Module.finrank F2 C.stabilizer

/-- Symplectic isotropy bounds the stabilizer rank by the physical qubit count. -/
theorem stabilizer_finrank_le {n : ℕ} (C : BinaryStabilizer n) :
    Module.finrank F2 C.stabilizer≤n := by
  have hrank : Module.finrank F2 C.centralizer =
      2*n-Module.finrank F2 C.stabilizer := by
    rw [C.centralizer_eq_orthogonal]
    exact (LinearMap.BilinForm.finrank_orthogonal
      (B:=symplecticBilin n) (symplecticBilin_nondegenerate n)
      (symplecticBilin_isRefl n) C.stabilizer).trans (by rw [SeedRank.pauli_finrank])
  have hle : Module.finrank F2 C.stabilizer≤Module.finrank F2 C.centralizer :=
    Submodule.finrank_mono C.stabilizer_le_centralizer
  have hambient : Module.finrank F2 C.stabilizer≤2*n := by
    simpa only [SeedRank.pauli_finrank] using C.stabilizer.finrank_le
  omega

@[simp] theorem encodedQubits_add_rank {n : ℕ} (C : BinaryStabilizer n) :
    C.encodedQubits+Module.finrank F2 C.stabilizer=n :=
  Nat.sub_add_cancel C.stabilizer_finrank_le

theorem encodedQubits_le {n : ℕ} (C : BinaryStabilizer n) : C.encodedQubits≤n :=
  Nat.sub_le _ _

theorem encodedQubits_pos_iff {n : ℕ} (C : BinaryStabilizer n) :
    0<C.encodedQubits ↔ Module.finrank F2 C.stabilizer<n := Nat.sub_pos_iff_lt

theorem hasLogical_of_encodedQubits_pos {n : ℕ} (C : BinaryStabilizer n)
    (h : 0<C.encodedQubits) : C.HasLogical :=
  SeedRank.hasLogical_of_finrank_lt C (C.encodedQubits_pos_iff.mp h)

/-- Redundant generators are allowed, and yield an honest lower dimension bound. -/
theorem encodedQubits_ofCommutingRows_lower {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι→Pauli n) (h : ∀ i j, symplectic (g i) (g j)=0) :
    n-Fintype.card ι≤(BinaryStabilizer.ofCommutingRows g h).encodedQubits :=
  Nat.sub_le_sub_left (SeedRank.commutingRows_finrank_le_card g h) n

/-- A nonzero ordinary logical sector is exactly positive encoded dimension. -/
theorem encodedQubits_pos_iff_hasLogical {n : ℕ} (C : BinaryStabilizer n) :
    0<C.encodedQubits ↔ C.HasLogical := by
  constructor
  · exact C.hasLogical_of_encodedQubits_pos
  · rintro ⟨p,hp,hnot⟩
    by_contra hzero
    have hr : Module.finrank F2 C.stabilizer=n := by
      have hsum := C.encodedQubits_add_rank
      omega
    have hc : Module.finrank F2 C.centralizer=n := by
      rw [C.centralizer_eq_orthogonal]
      have h := LinearMap.BilinForm.finrank_orthogonal
        (B:=symplecticBilin n) (symplecticBilin_nondegenerate n)
        (symplecticBilin_isRefl n) C.stabilizer
      simpa only [SeedRank.pauli_finrank,hr,Nat.mul_sub_left_distrib,Nat.mul_one,
        show 2*n-n=n by omega] using h
    have heq : C.stabilizer=C.centralizer :=
      Submodule.eq_of_le_of_finrank_eq C.stabilizer_le_centralizer (hr.trans hc.symm)
    exact hnot (heq.symm ▸ hp)
end FractionalDimension.BinaryStabilizer

namespace FractionalDimension.TannerSeed

variable {G I J U V R Z : Type*}
  [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype Z]

/-- Actual seed encoded dimension is linear in the actual original group size
whenever the fixed local row counts satisfy the printed positive-rate condition. -/
theorem encodedQubits_lower
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : Z→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0) :
    Fintype.card G * (Fintype.card I*Fintype.card J-
      (2*Fintype.card U*Fintype.card V+2*Fintype.card R*Fintype.card Z)) ≤
      (code a b invI invJ u v r z hA hB).encodedQubits := by
  have h := BinaryStabilizer.encodedQubits_ofCommutingRows_lower
    (generator a b invI invJ u v r z)
    (generators_commute a b invI invJ u v r z hA hB)
  change _ ≤ (code a b invI invJ u v r z hA hB).encodedQubits at h
  simp only [face_card,generator_card] at h
  have hid : Fintype.card G * (Fintype.card I*Fintype.card J-
      (2*Fintype.card U*Fintype.card V+2*Fintype.card R*Fintype.card Z)) =
      Fintype.card G*Fintype.card I*Fintype.card J-
      (2*Fintype.card G*Fintype.card U*Fintype.card V+
       2*Fintype.card G*Fintype.card R*Fintype.card Z) := by
    rw [Nat.mul_sub_left_distrib]
    congr 1 <;> ring
  exact hid.le.trans h

/-- For fixed positive-rate local row counts, the actual seed k is between
one and a fixed constant times the original group cardinality. -/
theorem encodedQubits_between_group_and_faces
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : Z→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hlocal : 2*Fintype.card U*Fintype.card V+2*Fintype.card R*Fintype.card Z <
      Fintype.card I*Fintype.card J) :
    Fintype.card G≤(code a b invI invJ u v r z hA hB).encodedQubits ∧
    (code a b invI invJ u v r z hA hB).encodedQubits≤
      Fintype.card G*Fintype.card I*Fintype.card J := by
  constructor
  · have hd : 1≤Fintype.card I*Fintype.card J-
        (2*Fintype.card U*Fintype.card V+2*Fintype.card R*Fintype.card Z) := by omega
    have hm := Nat.mul_le_mul_left (Fintype.card G) hd
    have hm2 : Fintype.card G ≤ Fintype.card G * (Fintype.card I*Fintype.card J-
        (2*Fintype.card U*Fintype.card V+2*Fintype.card R*Fintype.card Z)) := by
      simpa only [Nat.mul_one] using hm
    exact hm2.trans (encodedQubits_lower a b invI invJ u v r z hA hB)
  · simpa only [face_card] using
      (code a b invI invJ u v r z hA hB).encodedQubits_le
end FractionalDimension.TannerSeed