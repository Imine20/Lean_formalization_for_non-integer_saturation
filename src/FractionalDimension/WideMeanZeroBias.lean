import FractionalDimension.WideMeanZeroTransfer
namespace FractionalDimension.WideMeanZero
open scoped BigOperators
open WideReplacement WideCompression WideWordOccurrences CongruenceExpanders
noncomputable section
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X]

def meanFiber (a : X → G) :
    EuclideanSpace ℝ (Coordinates G) →L[ℝ] EuclideanSpace ℝ (Coordinates G) :=
  (Fintype.card X : ℝ)⁻¹ • ∑ x, fiber a x

theorem meanFiber_norm (a : X → G) (b : ℝ)
    (hb : GKDistance.SpectralBound (normalizedAdj a) b) : ‖meanFiber a‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb.1
  intro v
  let f := inclusion v
  have hf : (∑ g, f g) = 0 := (coordinates.symm v).property
  have he : inclusion (meanFiber a v) = WithLp.toLp 2 (normalizedAdj a (fun g => f g)) := by
    simp only [meanFiber, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      map_smul, map_sum, inclusion_fiber]
    ext g
    simp only [PiLp.smul_apply, euclidean_sum_apply]
    rfl
  have hh := hb.2 (fun g => f g) hf
  have hs : ‖inclusion (meanFiber a v)‖^2 ≤ b^2 * ‖f‖^2 := by
    rw [he]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, GKDistance.energy] using hh
  rw [inclusion_norm, show ‖f‖ = ‖v‖ from inclusion_norm v] at hs
  have hp : 0 ≤ b * ‖v‖ := mul_nonneg hb.1 (norm_nonneg v)
  exact (sq_le_sq₀ (norm_nonneg _) hp).mp (by simpa only [mul_pow] using hs)
end
end FractionalDimension.WideMeanZero

namespace FractionalDimension.WideBias
open scoped BigOperators
open WideReplacement WideCompression
noncomputable section
variable {X K : Type*} [Fintype X] [Nonempty X] [Fintype K]

def reindex := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm K X)

def embedOuter : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ (X × K) :=
  reindex.toContinuousLinearEquiv.toContinuousLinearMap.comp (embed (Y := X))

def extractOuter : EuclideanSpace ℝ (X × K) →L[ℝ] EuclideanSpace ℝ K :=
  (extract (Y := X)).comp reindex.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem embedOuter_norm : ‖embedOuter (X := X) (K := K)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖reindex (embed v)‖ ≤ 1 * ‖v‖
  simp

theorem extractOuter_norm : ‖extractOuter (X := X) (K := K)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖extract (reindex.symm v)‖ ≤ 1 * ‖v‖
  simpa [extract, LinearMap.mkContinuous_apply] using extractLinear_norm_le (reindex.symm v)

theorem projection_eq : baseProjection (X := X) (K := K) = embedOuter.comp extractOuter := by
  ext v p
  change (Fintype.card X : ℝ)⁻¹ * (∑ x, v (x,p.2)) =
    (cloudScale X)⁻¹ * ((cloudScale X)⁻¹ * ∑ x, v (x,p.2))
  rw [← mul_assoc, ← cloudScale_sq (Y := X)]
  ring

theorem compressed_fiber (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    extractOuter.comp ((baseFiber F hF).comp embedOuter) =
      (Fintype.card X : ℝ)⁻¹ • ∑ x, F x := by
  ext v k
  simp only [ContinuousLinearMap.comp_apply]
  change (cloudScale X)⁻¹ * (∑ x, baseFiber F hF (embedOuter v) (x,k)) = _
  simp only [baseFiber_apply]
  change (cloudScale X)⁻¹ * (∑ x, F x
    (WithLp.toLp 2 (fun k => (cloudScale X)⁻¹ * v k)) k) = _
  have hv : (WithLp.toLp 2 (fun k => (cloudScale X)⁻¹ * v k) : EuclideanSpace ℝ K) =
      (cloudScale X)⁻¹ • v := rfl
  rw [hv]
  simp only [map_smul, PiLp.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, euclidean_sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← mul_assoc, ← cloudScale_sq (Y := X)]
  ring

/-- Bias comes from the actual average fiber, with no expectation certificate. -/
theorem projected_fiber_norm (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (hmean : ‖(Fintype.card X : ℝ)⁻¹ • ∑ x, F x‖ ≤ b) :
    ‖((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp baseProjection‖ ≤ b := by
  have he : ((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp baseProjection =
      embedOuter.comp ((extractOuter.comp ((baseFiber F hF).comp embedOuter)).comp extractOuter) := by
    rw [projection_eq]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [he, compressed_fiber]
  calc
    _ ≤ ‖embedOuter (X := X) (K := K)‖ *
        (‖(Fintype.card X : ℝ)⁻¹ • ∑ x, F x‖ * ‖extractOuter (X := X) (K := K)‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (b * 1) := mul_le_mul embedOuter_norm
      (mul_le_mul hmean extractOuter_norm (norm_nonneg _) hb) (by positivity) (by norm_num)
    _ = b := by ring
end
end FractionalDimension.WideBias
