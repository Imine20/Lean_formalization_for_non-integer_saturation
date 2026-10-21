import FractionalDimension.SubdivisionBoundaryNeighbors

/-!
# Exact unit-subdivision identification

At L = 1 the physical glued X, Q, Z vertices are exactly the original vertices.
The deduplicated matrices are the original binary matrices under these proved
bijections, so their original commutation transfers without extra face inputs.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- Original typed vertex IDs remain distinct in the actual gluing quotient. -/
theorem oldX_site_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (fun x : X => site C L (.oldX x)) := by
  intro x y h
  exact VertexKey.oldX.inj ((site_eq_iff_key_eq C L _ _).mp h)

theorem oldQ_site_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (fun q : Q => site C L (.oldQ q)) := by
  intro q r h
  exact VertexKey.oldQ.inj ((site_eq_iff_key_eq C L _ _).mp h)

theorem oldZ_site_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (fun z : Z => site C L (.oldZ z)) := by
  intro z w h
  exact VertexKey.oldZ.inj ((site_eq_iff_key_eq C L _ _).mp h)

/-- Exact X-check labels at unit subdivision. -/
noncomputable def oldXEquivUnit (C : TannerSquares X Q Z F) : X ≃ XSite C 1 :=
  Equiv.ofBijective (fun x => ⟨site C 1 (.oldX x), rfl⟩) (by
    constructor
    · intro x y h
      exact oldX_site_injective C 1 (congrArg Subtype.val h)
    · intro v
      rcases xSite_normal_form C 1 (by decide) v with ⟨x, hx⟩ | ⟨e, t, ht0, htL, _⟩ | ⟨f, p, hp, _⟩
      · exact ⟨x, Subtype.ext hx.symm⟩
      · omega
      · have := hp.1
        have := hp.2.1
        omega)

/-- Exact original data-qubit labels at unit subdivision. -/
noncomputable def oldQEquivUnit (C : TannerSquares X Q Z F) : Q ≃ QSite C 1 :=
  Equiv.ofBijective (fun q => ⟨site C 1 (.oldQ q), rfl⟩) (by
    constructor
    · intro q r h
      exact oldQ_site_injective C 1 (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      cases site_normalForm C 1 (by decide) v with
      | oldX x => simp [level_site, rawKey, keyLevel] at hv
      | oldQ q => exact ⟨q, rfl⟩
      | oldZ z => simp [level_site, rawKey, keyLevel] at hv
      | xEdge e t ht0 htL => omega
      | zEdge e t ht0 htL => omega
      | interior f p hp =>
        have := hp.1
        have := hp.2.1
        omega)

/-- Exact Z-check labels at unit subdivision. -/
noncomputable def oldZEquivUnit (C : TannerSquares X Q Z F) : Z ≃ ZSite C 1 :=
  Equiv.ofBijective (fun z => ⟨site C 1 (.oldZ z), rfl⟩) (by
    constructor
    · intro z w h
      exact oldZ_site_injective C 1 (congrArg Subtype.val h)
    · intro v
      rcases zSite_normal_form C 1 (by decide) v with ⟨z, hz⟩ | ⟨e, t, ht0, htL, _⟩ | ⟨f, p, hp, _⟩
      · exact ⟨z, Subtype.ext hz.symm⟩
      · omega
      · have := hp.1
        have := hp.2.1
        omega)

@[simp] theorem oldXEquivUnit_val (C : TannerSquares X Q Z F) (x : X) :
    (oldXEquivUnit C x).val = site C 1 (.oldX x) := rfl

@[simp] theorem oldQEquivUnit_val (C : TannerSquares X Q Z F) (q : Q) :
    (oldQEquivUnit C q).val = site C 1 (.oldQ q) := rfl

@[simp] theorem oldZEquivUnit_val (C : TannerSquares X Q Z F) (z : Z) :
    (oldZEquivUnit C z).val = site C 1 (.oldZ z) := rfl

/-- Unit physical adjacency is exactly original binary X incidence. -/
theorem unit_oldX_oldQ_iff (C : TannerSquares X Q Z F) (x : X) (q : Q) :
    UnitAdj C 1 (site C 1 (.oldX x)) (site C 1 (.oldQ q)) ↔ C.HX x q = 1 := by
  rw [oldX_unitAdj_iff C 1 (by decide)]
  constructor
  · rintro ⟨e, hex, hq⟩
    have hk := (site_eq_iff_key_eq C 1 _ _).mp hq
    have hqe : q = e.val.2 := by simpa [rawKey, firstStep] using hk
    simpa only [hex, ← hqe] using e.property
  · intro h
    refine ⟨⟨(x, q), h⟩, rfl, ?_⟩
    apply (site_eq_iff_key_eq C 1 _ _).mpr
    simp [rawKey, firstStep]

/-- Unit physical adjacency is exactly original binary Z incidence. -/
theorem unit_oldZ_oldQ_iff (C : TannerSquares X Q Z F) (z : Z) (q : Q) :
    UnitAdj C 1 (site C 1 (.oldZ z)) (site C 1 (.oldQ q)) ↔ C.HZ z q = 1 := by
  rw [oldZ_unitAdj_iff C 1 (by decide)]
  constructor
  · rintro ⟨e, hez, hq⟩
    have hk := (site_eq_iff_key_eq C 1 _ _).mp hq
    have hqe : q = e.val.2 := by simpa [rawKey, firstStep] using hk
    simpa only [hez, ← hqe] using e.property
  · intro h
    refine ⟨⟨(z, q), h⟩, rfl, ?_⟩
    apply (site_eq_iff_key_eq C 1 _ _).mpr
    simp [rawKey, firstStep]

open scoped Classical

theorem f2_indicator_eq (a : F2) : (if a = 1 then (1 : F2) else 0) = a := by
  fin_cases a
  · exact if_neg (zero_ne_one : (0 : F2) ≠ 1)
  · exact if_pos rfl

/-- Exact equality of the original and physical X-matrix entries at L = 1. -/
theorem unit_HXsub_entry (C : TannerSquares X Q Z F) (x : X) (q : Q) :
    HXsub C 1 (oldXEquivUnit C x) (oldQEquivUnit C q) = C.HX x q := by
  classical
  change (if UnitAdj C 1 (site C 1 (.oldX x)) (site C 1 (.oldQ q)) then (1 : F2) else 0) = _
  rw [unit_oldX_oldQ_iff]
  by_cases h : C.HX x q = 1
  · simp [h]
  · simpa only [if_neg h] using f2_indicator_eq (C.HX x q)

/-- Exact equality of the original and physical Z-matrix entries at L = 1. -/
theorem unit_HZsub_entry (C : TannerSquares X Q Z F) (z : Z) (q : Q) :
    HZsub C 1 (oldZEquivUnit C z) (oldQEquivUnit C q) = C.HZ z q := by
  classical
  change (if UnitAdj C 1 (site C 1 (.oldZ z)) (site C 1 (.oldQ q)) then (1 : F2) else 0) = _
  rw [unit_oldZ_oldQ_iff]
  by_cases h : C.HZ z q = 1
  · simp [h]
  · simpa only [if_neg h] using f2_indicator_eq (C.HZ z q)

section FiniteUnit
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Original CSS row orthogonality transfers to every actual unit-subdivision row. -/
theorem unit_physical_rows_orthogonal (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (x : XSite C 1) (z : ZSite C 1) :
    (∑ q : QSite C 1, HXsub C 1 x q * HZsub C 1 z q) = 0 := by
  classical
  obtain ⟨ox, rfl⟩ := (oldXEquivUnit C).surjective x
  obtain ⟨oz, rfl⟩ := (oldZEquivUnit C).surjective z
  calc
    _ = ∑ q : Q, HXsub C 1 (oldXEquivUnit C ox) (oldQEquivUnit C q) *
        HZsub C 1 (oldZEquivUnit C oz) (oldQEquivUnit C q) :=
      ((oldQEquivUnit C).sum_comp _).symm
    _ = ∑ q : Q, C.HX ox q * C.HZ oz q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [unit_HXsub_entry, unit_HZsub_entry]
    _ = 0 := horth ox oz

/-- Exact global physical commutation for L = 1, proved from original commutation. -/
theorem unit_physical_matrices_commute (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0) :
    HXsub C 1 * (HZsub C 1).transpose = 0 := by
  ext x z
  exact unit_physical_rows_orthogonal C horth x z

end FiniteUnit

end FractionalDimension.Subdivision