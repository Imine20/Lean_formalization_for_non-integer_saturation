import FractionalDimension.KPDecompositionRectangle

namespace FractionalDimension.KPLowRankIntersection
open GKDistance
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def colSpan (x : I → J → F2) : Submodule F2 (I → F2) :=
  Submodule.span F2 (Set.range (fun j => fun i => x i j))
noncomputable def rowSpan (x : I → J → F2) : Submodule F2 (J → F2) :=
  Submodule.span F2 (Set.range x)

/-- A column operator only takes linear combinations of existing rows. -/
theorem operator_rows (P : (I → F2) →ₗ[F2] (I → F2)) (x : I → J → F2) :
    rowSpan (fun i j => P (fun k => x k j) i) ≤ rowSpan x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact KPDecompositionRectangle.column_operator_rowSpace P (rowSpan x) x
    (fun k => Submodule.subset_span ⟨k,rfl⟩) i

/-- Column span transforms by the actual linear operator. -/
theorem operator_cols (P : (I → F2) →ₗ[F2] (I → F2)) (x : I → J → F2) :
    colSpan (fun i j => P (fun k => x k j) i) = (colSpan x).map P := by
  simp only [colSpan, Submodule.map_span]
  congr 1
  exact (Set.range_comp P (fun j => fun i => x i j))

/-- Rank-nullity on a subspace, expressed in the ambient space. -/
theorem map_intersection_dimension {W : Type*} [AddCommGroup W] [Module F2 W]
    (V C : Submodule F2 (I → F2))
    (P : (I → F2) →ₗ[F2] W) (hker : LinearMap.ker P = C) :
    Module.finrank F2 (V.map P) + Module.finrank F2 (V ⊓ C : Submodule F2 (I → F2)) =
      Module.finrank F2 V := by
  have h := LinearMap.finrank_range_add_finrank_ker (P.comp V.subtype)
  have hr : LinearMap.range (P.comp V.subtype) = V.map P := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨v,hv⟩; exact ⟨v.val,v.property,hv⟩
    · rintro ⟨v,hv,he⟩; exact ⟨⟨v,hv⟩,he⟩
  have hk : (LinearMap.ker (P.comp V.subtype)).map V.subtype = V ⊓ C := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property, by rw [← hker]; exact hu⟩
    · rintro ⟨hv,hc⟩
      exact ⟨⟨v,hv⟩, by simpa [← hker] using hc, rfl⟩
  rw [hr] at h
  rw [← hk, Submodule.finrank_map_subtype_eq]
  exact h

/-- Equality of row and column dimensions, proved over the frozen binary field. -/
theorem row_col_dimension (x : I → J → F2) :
    Module.finrank F2 (rowSpan x) = Module.finrank F2 (colSpan x) := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin x) =
      (dotBilin (K := J)).orthogonal (rowSpan x) := by
    ext v
    constructor
    · intro hv u hu
      have hv' : ∀ i, ∑ j, x i j * v j = 0 := fun i => congrFun hv i
      change dotBilin u v = 0
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨i,rfl⟩ := hu; exact hv' i
      | zero => simp
      | add a b ha hb h1 h2 => simp [map_add, h1, h2]
      | smul a b hb h => simp [map_smul, h]
    · intro hv
      ext i
      exact hv (x i) (Submodule.subset_span ⟨i,rfl⟩)
  have hrank : Module.finrank F2 (LinearMap.range (Matrix.mulVecLin x)) =
      Module.finrank F2 (colSpan x) := by
    exact congrArg (fun W : Submodule F2 (I → F2) => Module.finrank F2 W)
      (Matrix.range_mulVecLin (fun i j => x i j))
  have hkerRank : Module.finrank F2 (LinearMap.ker (Matrix.mulVecLin x)) =
      Module.finrank F2 (J → F2) - Module.finrank F2 (rowSpan x) :=
    (congrArg (fun W : Submodule F2 (J → F2) => Module.finrank F2 W) hk).trans
      (LinearMap.BilinForm.finrank_orthogonal
        (B := dotBilin (K := J)) dotBilin_nondegenerate (rowSpan x))
  have h := (congrArg₂ (fun a b : ℕ => a + b) hrank hkerRank).symm.trans
    (LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin x))
  have hb := (rowSpan x).finrank_le
  simp only [Module.finrank_fintype_fun_eq_card] at h hb
  change Module.finrank F2 (colSpan x) +
    (Fintype.card J - Module.finrank F2 (rowSpan x)) = Fintype.card J at h
  omega

/-- The quotient by CA realized inside the coordinate space, with exact kernel. -/
theorem exists_quotient_projection (CA : Submodule F2 (I → F2)) :
    ∃ Q : (I → F2) →ₗ[F2] (I → F2), LinearMap.ker Q = CA := by
  obtain ⟨g,hg⟩ := CA.subtype.exists_leftInverse_of_injective CA.ker_subtype
  refine ⟨LinearMap.id - CA.subtype.comp g, ?_⟩
  ext v
  change v - (g v).val = 0 ↔ v ∈ CA
  constructor
  · intro h; rw [sub_eq_zero] at h; rw [h]; exact (g v).property
  · intro hv
    have h := LinearMap.congr_fun hg (⟨v,hv⟩ : CA)
    exact sub_eq_zero.mpr (congrArg Subtype.val h).symm

/-- The remaining quotient rows lie in the actual row-code intersection. -/
theorem projected_rows_intersection
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (Q : (I → F2) →ₗ[F2] (I → F2)) (hker : LinearMap.ker Q = CA)
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB) :
    rowSpan (fun i j => Q (fun k => x k j) i) ≤ rowSpan x ⊓ CB := by
  refine le_inf (operator_rows Q x) ?_
  obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hx
  have heq : (fun i j => Q (fun k => x k j) i) =
      (fun i j => Q (fun k => r k j) i) := by
    ext i j
    have hz : Q (fun k => c k j) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hker]; exact hc j
    rw [← he]
    change Q ((fun k => c k j) + (fun k => r k j)) i = _
    rw [map_add, hz, zero_add]
  rw [heq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact KPDecompositionRectangle.column_operator_rowSpace Q CB r hr i

/-- KP's deterministic rank/intersection inequality for every actual sum-code word. -/
theorem rank_intersection_bound
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB) :
    Module.finrank F2 (colSpan x) ≤
      Module.finrank F2 (colSpan x ⊓ CA : Submodule F2 (I → F2)) +
      Module.finrank F2 (rowSpan x ⊓ CB : Submodule F2 (J → F2)) := by
  obtain ⟨Q,hQ⟩ := exists_quotient_projection CA
  have hn := map_intersection_dimension (colSpan x) CA Q hQ
  have hb := Submodule.finrank_mono (projected_rows_intersection CA CB Q hQ x hx)
  rw [row_col_dimension, operator_cols] at hb
  omega

/-- Exact column-rank loss under the genuine quotient projection modulo CA. -/
theorem quotient_column_rank (CA : Submodule F2 (I → F2)) (x : I → J → F2) :
    Module.finrank F2 ((colSpan x).map CA.mkQ) =
      Module.finrank F2 (colSpan x) -
        Module.finrank F2 (colSpan x ⊓ CA : Submodule F2 (I → F2)) := by
  have h := map_intersection_dimension (colSpan x) CA CA.mkQ CA.ker_mkQ
  omega

end FractionalDimension.KPLowRankIntersection
