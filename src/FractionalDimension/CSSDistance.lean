import FractionalDimension.CSSMatrices

/-!
# Ordinary Pauli distance is the minimum of the CSS pure-sector distances

The centralizing components are proved directly against every named CSS row
and then extended over the full span. The pure-logical alternative and the
weight comparison are theorems, not assumptions or certificate fields.
-/

namespace FractionalDimension
namespace CSSDistance

variable {n xChecks zChecks : ℕ}

theorem pureX_weight_le (p : Pauli n) : pauliWeight (p.1, 0) ≤ pauliWeight p := by
  classical
  apply Finset.card_le_card
  intro i hi
  have hx : p.1 i ≠ 0 := by
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact h
    · exact (h rfl).elim
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hx⟩

theorem pureZ_weight_le (p : Pauli n) : pauliWeight (0, p.2) ≤ pauliWeight p := by
  classical
  apply Finset.card_le_card
  intro i hi
  have hz : p.2 i ≠ 0 := by
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact (h rfl).elim
    · exact h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hz⟩

theorem pureX_mem_centralizer
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (p : Pauli n)
    (hp : p ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer) :
    (p.1, 0) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer := by
  intro s hs
  change s ∈ Submodule.span F2 (Set.range (CSSMatrices.row HX HZ)) at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    cases i with
    | inl i => simp [CSSMatrices.row, symplectic]
    | inr i =>
      have h := hp (CSSMatrices.row HX HZ (Sum.inr i))
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
      simpa [CSSMatrices.row, symplectic] using h
  | zero => exact symplectic_zero_right _
  | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
  | smul a s _ hs => rw [symplectic_smul_right, hs, smul_zero]

theorem pureZ_mem_centralizer
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (p : Pauli n)
    (hp : p ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer) :
    (0, p.2) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer := by
  intro s hs
  change s ∈ Submodule.span F2 (Set.range (CSSMatrices.row HX HZ)) at hs
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    cases i with
    | inl i =>
      have h := hp (CSSMatrices.row HX HZ (Sum.inl i))
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      simpa [CSSMatrices.row, symplectic] using h
    | inr i => simp [CSSMatrices.row, symplectic]
  | zero => exact symplectic_zero_right _
  | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
  | smul a s _ hs => rw [symplectic_smul_right, hs, smul_zero]

/-- Every CSS logical has a nontrivial pure logical component. -/
theorem logical_pure_component
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (p : Pauli n)
    (hp : (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical p) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (p.1, 0) ∨
      (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (0, p.2) := by
  have hX := pureX_mem_centralizer HX HZ orthogonal p hp.1
  have hZ := pureZ_mem_centralizer HX HZ orthogonal p hp.1
  by_cases hx : (p.1, 0) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer
  · right
    refine ⟨hZ, ?_⟩
    intro hz
    apply hp.2
    have h := (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.add_mem hx hz
    simpa using h
  · exact Or.inl ⟨hX, hx⟩

/-- The pure logical component can always be chosen with no larger ordinary weight. -/
theorem logical_pure_component_weight
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (p : Pauli n)
    (hp : (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical p) :
    ((CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (p.1, 0) ∧
      pauliWeight (p.1, 0) ≤ pauliWeight p) ∨
    ((CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (0, p.2) ∧
      pauliWeight (0, p.2) ≤ pauliWeight p) := by
  rcases logical_pure_component HX HZ orthogonal p hp with hx | hz
  · exact Or.inl ⟨hx, pureX_weight_le p⟩
  · exact Or.inr ⟨hz, pureZ_weight_le p⟩

def PureXDistanceAtLeast (C : BinaryStabilizer n) (d : ℕ) : Prop :=
  ∀ x : Fin n → F2, C.Logical (x, 0) → d ≤ pauliWeight (x, 0)

def PureZDistanceAtLeast (C : BinaryStabilizer n) (d : ℕ) : Prop :=
  ∀ z : Fin n → F2, C.Logical (0, z) → d ≤ pauliWeight (0, z)

/-- Distinct pure-sector certificates yield an ordinary-distance certificate
at their minimum, including mixed X/Z Paulis. -/
theorem distanceAtLeast_min_of_pure_sectors
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (dX dZ : ℕ)
    (hX : PureXDistanceAtLeast (CSSMatrices.toBinaryStabilizer HX HZ orthogonal) dX)
    (hZ : PureZDistanceAtLeast (CSSMatrices.toBinaryStabilizer HX HZ orthogonal) dZ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).DistanceAtLeast (min dX dZ) := by
  intro p hp
  rcases logical_pure_component HX HZ orthogonal p hp with hx | hz
  · exact (min_le_left dX dZ).trans ((hX p.1 hx).trans (pureX_weight_le p))
  · exact (min_le_right dX dZ).trans ((hZ p.2 hz).trans (pureZ_weight_le p))

/-- Exact equivalence of the ordinary lower-bound certificate and the two
pure-sector lower-bound certificates at a common threshold. -/
theorem distanceAtLeast_iff_pure_sectors
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (d : ℕ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).DistanceAtLeast d ↔
      PureXDistanceAtLeast (CSSMatrices.toBinaryStabilizer HX HZ orthogonal) d ∧
      PureZDistanceAtLeast (CSSMatrices.toBinaryStabilizer HX HZ orthogonal) d := by
  constructor
  · intro h
    exact ⟨fun x hx => h (x, 0) hx, fun z hz => h (0, z) hz⟩
  · rintro ⟨hX, hZ⟩
    simpa only [min_self] using distanceAtLeast_min_of_pure_sectors HX HZ orthogonal d d hX hZ


/-- The span of the named binary rows of a check matrix. -/
def rowSpace {checks : ℕ} (H : Matrix (Fin checks) (Fin n) F2) :
    Submodule F2 (Fin n → F2) :=
  Submodule.span F2 (Set.range H)

theorem pureX_mem_stabilizer_of_mem_rowSpace
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0)
    (x : Fin n → F2) (hx : x ∈ rowSpace HX) :
    (x, 0) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa using (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.add_mem hx hy
  | smul a x _ hx =>
    simpa using (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.smul_mem a hx

theorem pureZ_mem_stabilizer_of_mem_rowSpace
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0)
    (z : Fin n → F2) (hz : z ∈ rowSpace HZ) :
    (0, z) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simpa using (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.add_mem hx hy
  | smul a x _ hx =>
    simpa using (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.smul_mem a hx

/-- The full CSS stabilizer is precisely the product of the two row spaces. -/
theorem stabilizer_eq_prod_rowSpaces
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer =
      (rowSpace HX).prod (rowSpace HZ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    cases i with
    | inl i => exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
    | inr j => exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
  · intro p hp
    have hx := pureX_mem_stabilizer_of_mem_rowSpace HX HZ orthogonal p.1 hp.1
    have hz := pureZ_mem_stabilizer_of_mem_rowSpace HX HZ orthogonal p.2 hp.2
    simpa using (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer.add_mem hx hz

theorem pureX_mem_centralizer_iff_mulVec_eq_zero
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (x : Fin n → F2) :
    (x, 0) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer ↔
      HZ.mulVec x = 0 := by
  constructor
  · intro hx
    funext j
    have h := hx (CSSMatrices.row HX HZ (Sum.inr j))
      (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    simpa [CSSMatrices.row, symplectic, Matrix.mulVec, dotProduct, mul_comm] using h
  · intro hx s hs
    change s ∈ Submodule.span F2 (Set.range (CSSMatrices.row HX HZ)) at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      cases i with
      | inl i => simp [CSSMatrices.row, symplectic]
      | inr i =>
        have h := congrFun hx i
        simpa [CSSMatrices.row, symplectic, Matrix.mulVec, dotProduct, mul_comm] using h
    | zero => exact symplectic_zero_right _
    | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
    | smul a s _ hs => rw [symplectic_smul_right, hs, smul_zero]

theorem pureZ_mem_centralizer_iff_mulVec_eq_zero
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (z : Fin n → F2) :
    (0, z) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer ↔
      HX.mulVec z = 0 := by
  constructor
  · intro hz
    funext i
    have h := hz (CSSMatrices.row HX HZ (Sum.inl i))
      (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    simpa [CSSMatrices.row, symplectic, Matrix.mulVec, dotProduct, mul_comm,
      Finset.sum_neg_distrib] using h
  · intro hz s hs
    change s ∈ Submodule.span F2 (Set.range (CSSMatrices.row HX HZ)) at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      cases i with
      | inl i =>
        have h := congrFun hz i
        simpa [CSSMatrices.row, symplectic, Matrix.mulVec, dotProduct, mul_comm,
          Finset.sum_neg_distrib] using congrArg Neg.neg h
      | inr i => simp [CSSMatrices.row, symplectic]
    | zero => exact symplectic_zero_right _
    | add s t _ _ hs ht => rw [symplectic_add_right, hs, ht, zero_add]
    | smul a s _ hs => rw [symplectic_smul_right, hs, smul_zero]

/-- Exact pure-X logical condition: a kernel vector outside the X row space. -/
theorem logical_pureX_iff
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (x : Fin n → F2) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (x, 0) ↔
      HZ.mulVec x = 0 ∧ x ∉ rowSpace HX := by
  change ((x, 0) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer ∧
    (x, 0) ∉ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer) ↔ _
  rw [pureX_mem_centralizer_iff_mulVec_eq_zero]
  simp only [stabilizer_eq_prod_rowSpaces, Submodule.mem_prod,
    Submodule.zero_mem, and_true]

/-- Exact pure-Z logical condition: a kernel vector outside the Z row space. -/
theorem logical_pureZ_iff
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orthogonal : HX * HZ.transpose = 0) (z : Fin n → F2) :
    (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).Logical (0, z) ↔
      HX.mulVec z = 0 ∧ z ∉ rowSpace HZ := by
  change ((0, z) ∈ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).centralizer ∧
    (0, z) ∉ (CSSMatrices.toBinaryStabilizer HX HZ orthogonal).stabilizer) ↔ _
  rw [pureZ_mem_centralizer_iff_mulVec_eq_zero]
  simp only [stabilizer_eq_prod_rowSpaces, Submodule.mem_prod,
    Submodule.zero_mem, true_and]

end CSSDistance
end FractionalDimension
