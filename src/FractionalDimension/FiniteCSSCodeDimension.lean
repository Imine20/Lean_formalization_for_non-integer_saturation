import FractionalDimension.CSSCodeDimension
import FractionalDimension.FiniteCSS
import FractionalDimension.SubdivisionHomology

/-! Matrix-preserving transport of the exact CSS dimension to arbitrary finite labels. -/
namespace FractionalDimension.FiniteCSSCodeDimension

universe u
variable {X Q Z : Type u}
  [Fintype X] [Fintype Q] [Fintype Z]

/-- Coordinate relabeling, with every original vector coordinate retained. -/
noncomputable def vectorReindex (A : Type*) [Fintype A] :
    (A → F2) ≃ₗ[F2] (Fin (Fintype.card A) → F2) :=
  LinearEquiv.funCongrLeft F2 F2 (Fintype.equivFin A).symm

/-- The original matrix contraction commutes with the actual `onFin` reindexing. -/
theorem mulVec_reindex {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B F2) (v : B → F2) :
    (FiniteCSS.onFin M).mulVecLin (vectorReindex B v) =
      vectorReindex A (M.mulVecLin v) := by
  classical
  ext i
  change (∑ j : Fin (Fintype.card B),
    M ((Fintype.equivFin A).symm i) ((Fintype.equivFin B).symm j) *
      v ((Fintype.equivFin B).symm j)) = _
  exact (Fintype.equivFin B).symm.sum_comp
    (fun j => M ((Fintype.equivFin A).symm i) j * v j)

/-- Reindexing reflects and preserves the actual full matrix range. -/
theorem mem_range_reindex {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B F2) (v : A → F2) :
    vectorReindex A v ∈ LinearMap.range (FiniteCSS.onFin M).mulVecLin ↔
      v ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(vectorReindex B).symm c, (vectorReindex A).injective ?_⟩
    rw [← mulVec_reindex, LinearEquiv.apply_symm_apply]
    exact hc
  · rintro ⟨c, rfl⟩
    exact ⟨vectorReindex B c, mulVec_reindex M c⟩

/-- The coordinate equivalence restricts to the exact kernel of the check matrix. -/
noncomputable def cyclesReindex (HZ : Matrix Z Q F2) :
    LinearMap.ker HZ.mulVecLin ≃ₗ[F2]
      LinearMap.ker (FiniteCSS.onFin HZ).mulVecLin where
  toFun v := ⟨vectorReindex Q v.val, by
    change (FiniteCSS.onFin HZ).mulVecLin (vectorReindex Q v.val) = 0
    rw [mulVec_reindex, v.property, map_zero]⟩
  invFun v := ⟨(vectorReindex Q).symm v.val, by
    apply (vectorReindex Z).injective
    rw [map_zero, ← mulVec_reindex, LinearEquiv.apply_symm_apply]
    exact v.property⟩
  left_inv v := Subtype.ext ((vectorReindex Q).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((vectorReindex Q).apply_symm_apply v.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The original finite-label quotient is equivalent to the indexed quotient,
by the actual coordinate map, including its entire boundary range. -/
noncomputable def xQuotientReindex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :
    Subdivision.finiteXQuotient HX HZ ≃ₗ[F2]
      CSSHomology.XQuotient (FiniteCSS.onFin HX) (FiniteCSS.onFin HZ) := by
  refine Submodule.Quotient.equiv _ _ (cyclesReindex HZ) ?_
  ext y
  rw [Submodule.mem_map]
  change (∃ x, x.val ∈ LinearMap.range HX.transpose.mulVecLin ∧
    cyclesReindex HZ x = y) ↔ y.val ∈ CSSDistance.rowSpace (FiniteCSS.onFin HX)
  rw [← CSSHomology.range_transpose_eq_rowSpace]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_range_reindex HX.transpose x.val).mpr hx
  · intro hy
    refine ⟨(cyclesReindex HZ).symm y, ?_, (cyclesReindex HZ).apply_symm_apply y⟩
    apply (mem_range_reindex HX.transpose _).mp
    change vectorReindex Q ((vectorReindex Q).symm y.val) ∈ _
    change y.val ∈ LinearMap.range (FiniteCSS.onFin HX.transpose).mulVecLin at hy
    simpa only [LinearEquiv.apply_symm_apply] using hy

/-- Dual matrix-preserving quotient transport. -/
noncomputable def zQuotientReindex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :
    Subdivision.finiteZQuotient HX HZ ≃ₗ[F2]
      CSSHomology.ZQuotient (FiniteCSS.onFin HX) (FiniteCSS.onFin HZ) :=
  xQuotientReindex HZ HX

/-- Exact encoded dimension on the original finite labels and actual X quotient. -/
theorem encodedQubits_eq_finiteXQuotient_finrank
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0) :
    (FiniteCSS.code HX HZ h).encodedQubits =
      Module.finrank F2 (Subdivision.finiteXQuotient HX HZ) := by
  rw [(xQuotientReindex HX HZ).finrank_eq]
  exact CSSCodeDimension.encodedQubits_eq_xQuotient_finrank
    (FiniteCSS.onFin HX) (FiniteCSS.onFin HZ) (FiniteCSS.onFin_orthogonal HX HZ h)

/-- Exact encoded dimension on the original finite labels and actual Z quotient. -/
theorem encodedQubits_eq_finiteZQuotient_finrank
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0) :
    (FiniteCSS.code HX HZ h).encodedQubits =
      Module.finrank F2 (Subdivision.finiteZQuotient HX HZ) := by
  rw [(zQuotientReindex HX HZ).finrank_eq]
  exact CSSCodeDimension.encodedQubits_eq_zQuotient_finrank
    (FiniteCSS.onFin HX) (FiniteCSS.onFin HZ) (FiniteCSS.onFin_orthogonal HX HZ h)

end FractionalDimension.FiniteCSSCodeDimension
