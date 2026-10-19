import Fourier
namespace ErasureOperators20261016
open CSSHilbert
open scoped BigOperators
noncomputable section
variable {n : ℕ} (R : Finset (Fin n))
abbrev Region := {i : Fin n // i ∈ R}
abbrev Outside := {i : Fin n // i ∉ R}
def restrict (x : Bits n) : B (Region R) := fun i => x i
def outside (x : Bits n) : B (Outside R) := fun i => x i
def join (u : B (Region R)) (v : B (Outside R)) : Bits n :=
  fun i => if h : i ∈ R then u ⟨i,h⟩ else v ⟨i,h⟩
@[simp] lemma restrict_join (u : B (Region R)) (v : B (Outside R)) :
    restrict R (join R u v) = u := by ext i; simp [restrict, join, i.property]
@[simp] lemma outside_join (u : B (Region R)) (v : B (Outside R)) :
    outside R (join R u v) = v := by ext i; simp [outside, join, i.property]
@[simp] lemma join_split (x : Bits n) : join R (restrict R x) (outside R x) = x := by
  ext i; simp [join, restrict, outside]
/-- Genuine computational coordinate split, including empty/full regions and n=0. -/
def coordinateSplit : Bits n ≃ B (Region R) × B (Outside R) where
  toFun x := (restrict R x, outside R x)
  invFun uv := join R uv.1 uv.2
  left_inv := join_split R
  right_inv uv := by simp

def extendBits (a : B (Region R)) : Bits n := join R a 0
lemma join_add (u a : B (Region R)) (v : B (Outside R)) :
    join R (u+a) v = join R u v + extendBits R a := by
  ext i; simp [join, extendBits]; split <;> simp
lemma restrict_add (x y : Bits n) : restrict R (x+y)=restrict R x+restrict R y := rfl
lemma dot_extend (b : B (Region R)) (x : Bits n) :
    dot (extendBits R b) x = pairing b (restrict R x) := by
  classical
  change (∑ i : Fin n, extendBits R b i * x i) = ∑ i : Region R, b i * x i
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ R)]
  have hzero : (∑ i : Outside R, extendBits R b i * x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [extendBits, join, dif_neg i.property, Pi.zero_apply, zero_mul]
  rw [hzero, add_zero]
  apply Finset.sum_congr (by ext; simp)
  intro i _
  simp only [extendBits, join, dif_pos i.property]

/-- Freeze the complementary computational coordinate, without tracing or averaging. -/
def slice (v : B (Outside R)) : Hilbert n →ₗ[ℂ] H (Region R) where
  toFun f := WithLp.toLp 2 (fun u => f (join R u v))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
/-- Actual local endomorphism tensored with outside identity, by computational slices. -/
def embed (T : Module.End ℂ (H (Region R))) : Module.End ℂ (Hilbert n) where
  toFun f := WithLp.toLp 2 (fun x => T (slice R (outside R x) f) (restrict R x))
  map_add' f g := by ext x; simp [slice, map_add]
  map_smul' c f := by ext x; simp [slice, map_smul]
@[simp] lemma embed_apply (T : Module.End ℂ (H (Region R))) (f : Hilbert n) (x : Bits n) :
    embed R T f x = T (slice R (outside R x) f) (restrict R x) := rfl

def embedding : Module.End ℂ (H (Region R)) →ₗ[ℂ] Module.End ℂ (Hilbert n) where
  toFun := embed R
  map_add' _ _ := by ext f x; rfl
  map_smul' _ _ := by ext f x; rfl

lemma embed_pauli (a b : B (Region R)) :
    embed R (pauli a b) = P (extendBits R a) (extendBits R b) := by
  ext f x
  simp only [embed_apply, pauli_apply, P_apply, dot_extend, restrict_add]
  rw [show restrict R (extendBits R a)=a from restrict_join R a 0]
  change sign (pairing b (restrict R x+a)) * f (join R (restrict R x+a) (outside R x)) = _
  rw [join_add, join_split]

lemma embed_id : embed R LinearMap.id = LinearMap.id := by
  ext f x
  change f (join R (restrict R x) (outside R x)) = f x
  rw [join_split]
lemma embed_comp (S T : Module.End ℂ (H (Region R))) :
    embed R (S.comp T) = (embed R S).comp (embed R T) := by
  ext f x
  simp only [embed_apply, LinearMap.comp_apply]
  have hs : slice R (outside R x) (embed R T f) = T (slice R (outside R x) f) := by
    ext u
    change T (slice R (outside R (join R u (outside R x))) f)
      (restrict R (join R u (outside R x))) = _
    rw [outside_join, restrict_join]
  rw [hs]

lemma embed_injective : Function.Injective (embed R) := by
  intro S T h
  ext g u
  let f : Hilbert n := WithLp.toLp 2 (fun x => g (restrict R x))
  have hs : slice R 0 f = g := by ext v; exact congrArg g (restrict_join R v 0)
  have he := congrArg (fun A : Module.End ℂ (Hilbert n) => A f (join R u 0)) h
  simp only [embed_apply, outside_join, hs] at he
  exact (congrArg (S g) (restrict_join R u 0)).symm.trans
    (he.trans (congrArg (T g) (restrict_join R u 0)))
lemma region_pauli_count : Fintype.card (B (Region R) × B (Region R)) = 4^R.card := by
  rw [pauli_count]
  congr 1
  exact Fintype.card_coe R

/-- A region matrix unit changes only its region coordinate; the outside coordinate is literal identity. -/
lemma embed_matrixUnit (u v : B (Region R)) (f : Hilbert n) (x : Bits n) :
    embed R (matrixUnit u v) f x =
      if restrict R x=u then f (join R v (outside R x)) else 0 := by
  classical
  simp only [embed_apply, matrixUnit, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.smul_apply, smul_eq_mul, ket, PiLp.toLp_apply]
  change f (join R v (outside R x)) * (if restrict R x=u then 1 else 0) = _
  split_ifs <;> simp

end
end ErasureOperators20261016
