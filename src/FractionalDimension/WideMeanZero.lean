import FractionalDimension.WideLabelPaths
namespace FractionalDimension.WideMeanZero
open scoped BigOperators
open WideReplacement WideWordOccurrences
noncomputable section
variable {G X : Type*} [Group G] [Fintype G]

def space : Submodule ℝ (EuclideanSpace ℝ G) where
  carrier := {v | ∑ g, v g = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change (∑ g, v g) = 0 at hv
    change (∑ g, w g) = 0 at hw
    change (∑ g, (v g + w g)) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro c v hv
    change (∑ g, v g) = 0 at hv
    change (∑ g, c * v g) = 0
    rw [← Finset.mul_sum, hv, mul_zero]

def actionLinear (a : G) : space (G := G) →ₗ[ℝ] space (G := G) where
  toFun v := ⟨WideWordOccurrences.regular (fun _ : Unit => a) () v.val, by
    change (∑ g, v.val (a*g)) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft a) (fun g => v.val g)).trans v.property⟩
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c v := by apply Subtype.ext; exact map_smul _ _ _

theorem actionLinear_norm (a : G) (v : space (G := G)) : ‖actionLinear a v‖ = ‖v‖ :=
  permutation_norm (Equiv.mulLeft a) v.val

def action (a : G) : space (G := G) →L[ℝ] space (G := G) :=
  (actionLinear a).mkContinuous 1 (fun v => by simpa only [one_mul] using le_of_eq (actionLinear_norm a v))

abbrev Coordinates (G : Type*) [Group G] [Fintype G] := Fin (Module.finrank ℝ (space (G := G)))

def coordinates : space (G := G) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Coordinates G) :=
  (stdOrthonormalBasis ℝ (space (G := G))).repr

/-- The actual regular action on the nontrivial representation, in an orthonormal basis. -/
def fiber (a : X → G) (x : X) :
    EuclideanSpace ℝ (Coordinates G) →L[ℝ] EuclideanSpace ℝ (Coordinates G) :=
  coordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((action (a x)).comp coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem fiber_norm_vector (a : X → G) (x : X)
    (v : EuclideanSpace ℝ (Coordinates G)) : ‖fiber a x v‖ = ‖v‖ := by
  change ‖coordinates (action (a x) (coordinates.symm v))‖ = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖actionLinear (a x) (coordinates.symm v)‖ = _
  rw [actionLinear_norm, LinearIsometryEquiv.norm_map]

theorem fiber_norm (a : X → G) (x : X) : ‖fiber a x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simp

/-- Concrete isometric inclusion from orthonormal nontrivial coordinates. -/
def inclusion : EuclideanSpace ℝ (Coordinates G) →L[ℝ] EuclideanSpace ℝ G :=
  (space (G := G)).subtypeL.comp coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem inclusion_norm (v : EuclideanSpace ℝ (Coordinates G)) :
    ‖inclusion v‖ = ‖v‖ := by
  change ‖coordinates.symm v‖ = _
  exact LinearIsometryEquiv.norm_map _ _

theorem inclusion_fiber (a : X → G) (x : X) (v : EuclideanSpace ℝ (Coordinates G)) :
    inclusion (fiber a x v) = WideWordOccurrences.regular a x (inclusion v) := by
  change (coordinates.symm (coordinates (action (a x) (coordinates.symm v)))).val = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl
end
end FractionalDimension.WideMeanZero
