import FractionalDimension.KPIntersection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The actual column span of the matrix, as a binary subspace. -/
def columnSpan (M : I → J → F2) : Submodule F2 (I → F2) :=
  Submodule.span F2 (Set.range (fun j i => M i j))

/-- The actual row span of the matrix. -/
def rowSpan (M : I → J → F2) : Submodule F2 (J → F2) :=
  Submodule.span F2 (Set.range M)

noncomputable def projectColumns (P : (I → F2) →ₗ[F2] (I → F2))
    (M : I → J → F2) : I → J → F2 := fun i j => P (fun k => M k j) i

/-- A projection killing CA turns sum-code membership into actual row containment. -/
theorem projected_rowSpan_le (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (P : (I → F2) →ₗ[F2] (I → F2))
    (hP : CA ≤ LinearMap.ker P) (M : I → J → F2)
    (hM : M ∈ colSpace CA ⊔ rowSpace CB) : rowSpan (projectColumns P M) ≤ CB := by
  classical
  obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.mp hM
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hcol (j : J) : (fun k => M k j) = (fun k => c k j) + (fun k => r k j) := by
    rw [← he]; rfl
  have hzero (j : J) : P (fun k => c k j) = 0 := hP (hc j)
  have expand (j : J) : (fun k => r k j) = ∑ k : I, r k j • Pi.single k 1 := by
    ext k
    simp [Pi.single_apply, mul_ite]
  have hh : projectColumns P M i = ∑ k : I, P (Pi.single k 1) i • r k := by
    ext j
    simp only [projectColumns, hcol, map_add, hzero, zero_add]
    rw [expand, map_sum]
    simp [Finset.sum_apply, mul_comm]
  rw [hh]
  exact CB.sum_mem (fun k _ => CB.smul_mem _ (hr k))

/-- Column application commutes exactly with the column span. -/
theorem columnSpan_project (P : (I → F2) →ₗ[F2] (I → F2)) (M : I → J → F2) :
    columnSpan (projectColumns P M) = (columnSpan M).map P := by
  rw [columnSpan, columnSpan, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩

/-- Finite matrix rank is the dimension of its genuine column span. -/
theorem rank_eq_columnSpan (M : I → J → F2) :
    Matrix.rank M = Module.finrank F2 (columnSpan M) := by
  classical
  exact Matrix.rank_eq_finrank_span_cols M

/-- Finite matrix rank is also the dimension of its genuine row span. -/
theorem rank_eq_rowSpan (M : I → J → F2) :
    Matrix.rank M = Module.finrank F2 (rowSpan M) := by
  classical
  exact Matrix.rank_eq_finrank_span_row M

/-- Rank-nullity for the actual projected matrix, with no probabilistic premise. -/
theorem projected_rank_add_intersection (CA : Submodule F2 (I → F2))
    (P : (I → F2) →ₗ[F2] (I → F2)) (hP : LinearMap.ker P = CA)
    (M : I → J → F2) :
    Matrix.rank (projectColumns P M) +
      Module.finrank F2 (CA ⊓ columnSpan M : Submodule F2 (I → F2)) = Matrix.rank M := by
  classical
  let V := columnSpan M
  have hr := (P.domRestrict V).finrank_range_add_finrank_ker
  have hk : (LinearMap.ker (P.domRestrict V)).map V.subtype = CA ⊓ V := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [← hP]; exact hy, y.property⟩
    · rintro ⟨hx, hv⟩
      exact ⟨⟨x, hv⟩, by change x ∈ LinearMap.ker P; rwa [hP], rfl⟩
  rw [rank_eq_columnSpan, columnSpan_project, rank_eq_columnSpan]
  rw [← LinearMap.range_domRestrict] 
  rw [← hk, Submodule.finrank_map_subtype_eq]
  exact hr

/-- The elementary rank split underlying the independent random-code bound. -/
theorem rank_split (CA : Submodule F2 (I → F2))
    (P : (I → F2) →ₗ[F2] (I → F2)) (hP : LinearMap.ker P = CA)
    (M : I → J → F2) (k : ℕ) (hk : 2*k ≤ Matrix.rank M + 1) :
    k ≤ Module.finrank F2 (CA ⊓ columnSpan M : Submodule F2 (I → F2)) ∨
      k ≤ Module.finrank F2 (rowSpan (projectColumns P M)) := by
  have h := projected_rank_add_intersection CA P hP M
  rw [rank_eq_rowSpan] at h
  omega

/-- A coordinate-valued projection with exactly the specified kernel exists. -/
theorem exists_projection_kernel (CA : Submodule F2 (I → F2)) :
    ∃ P : (I → F2) →ₗ[F2] (I → F2), LinearMap.ker P = CA := by
  obtain ⟨D, hD⟩ := CA.exists_isCompl
  exact ⟨Submodule.IsCompl.projection hD.symm, Submodule.IsCompl.projection_ker hD.symm⟩

end FractionalDimension.KPHighRankIndependent
