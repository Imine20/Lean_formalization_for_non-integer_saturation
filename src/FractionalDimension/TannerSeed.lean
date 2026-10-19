import FractionalDimension.CSSMatrices
import Mathlib.Tactic.Group

/-!
# The manuscript's occurrence-labeled left-right Tanner seed rows

The following finite matrix entries are the four actual corner formulas in the
fixed manuscript. Group values may repeat across occurrence labels. The inverse
label permutations act on local vector coordinates exactly as printed; no local
code invariance under those permutations is assumed.
-/

namespace FractionalDimension.TannerSeed

variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The physical face labels retain group and individual occurrence indices. -/
abbrev Face (G I J : Type*) := G × I × J

def x00 (h : G) (u : I → F2) (v : J → F2) (f : Face G I J) : F2 :=
  if h = f.1 then u f.2.1 * v f.2.2 else 0

def x11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (h : G) (u : I → F2) (v : J → F2) (f : Face G I J) : F2 :=
  if h = a f.2.1 * f.1 * b f.2.2 then
    u (invI f.2.1) * v (invJ f.2.2) else 0

def z10 (a : I → G) (invI : I ≃ I)
    (h : G) (r : I → F2) (z : J → F2) (f : Face G I J) : F2 :=
  if h = a f.2.1 * f.1 then r (invI f.2.1) * z f.2.2 else 0

def z01 (b : J → G) (invJ : J ≃ J)
    (h : G) (r : I → F2) (z : J → F2) (f : Face G I J) : F2 :=
  if h = f.1 * b f.2.2 then r f.2.1 * z (invJ f.2.2) else 0

/-- Coordinate order is immaterial, and this order exposes the shared edges. -/
def overlap (p q : Face G I J → F2) : F2 :=
  ∑ i : I, ∑ j : J, ∑ g : G, p (g, i, j) * q (g, i, j)

omit [Group G] in
lemma sum_at_group (h : G) (x : F2) (f : G → F2) :
    (∑ g : G, (if h = g then x else 0) * f g) = x * f h := by
  simp [ite_mul]

lemma sum_at_corner (a b h : G) (x : F2) (f : G → F2) :
    (∑ g : G, (if h = a * g * b then x else 0) * f g) =
      x * f (a⁻¹ * h * b⁻¹) := by
  have heq (g : G) : h = a * g * b ↔ g = a⁻¹ * h * b⁻¹ := by
    constructor
    · intro hg
      calc
        g = a⁻¹ * (a * g * b) * b⁻¹ := by group
        _ = a⁻¹ * h * b⁻¹ := by rw [<- hg]
    · intro hg
      rw [hg]
      group
  simp_rw [heq]
  simp [ite_mul]


lemma sum_tensor_dot {K : Type*} [Fintype K]
    (s t : F2) (v z : K → F2) (h : (∑ j : K, v j * z j) = 0) :
    (∑ j : K, (s * v j) * (t * z j)) = 0 := by
  calc
    _ = (s * t) * (∑ j : K, v j * z j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [h, mul_zero]

/-- An actual shared A-edge overlap vanishes by the local B-code duality. -/
theorem overlap_x00_z10 (a : I → G) (invI : I ≃ I)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hB : (∑ j : J, v j * z j) = 0) :
    overlap (x00 h u v) (z10 a invI k r z) = 0 := by
  unfold overlap
  simp only [x00, z10]
  simp_rw [sum_at_group]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hc : k = a i * h
  · simp only [hc, ite_true]
    exact sum_tensor_dot (u i) (r (invI i)) v z hB
  · simp [hc]

/-- An actual shared B-edge overlap vanishes by the local A-code duality. -/
theorem overlap_x00_z01 (b : J → G) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hA : (∑ i : I, u i * r i) = 0) :
    overlap (x00 h u v) (z01 b invJ k r z) = 0 := by
  unfold overlap
  simp only [x00, z01]
  simp_rw [sum_at_group]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hc : k = h * b j
  · simp only [hc, ite_true]
    simpa only [mul_comm] using sum_tensor_dot (v j) (z (invJ j)) u r hA
  · simp [hc]

/-- The inverse occurrence labels are reindexed together, without any
invariance assumption on either local code. -/
theorem overlap_x11_z10 (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hA : (∑ i : I, u i * r i) = 0) :
    overlap (x11 a b invI invJ h u v) (z10 a invI k r z) = 0 := by
  unfold overlap
  simp only [x11, z10]
  simp_rw [sum_at_corner]
  have hprod (i : I) (j : J) :
      a i * (a i)⁻¹ * h * (b j)⁻¹ = h * (b j)⁻¹ := by group
  simp only [<- mul_assoc, hprod]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hAinv : (∑ i : I, u (invI i) * r (invI i)) = 0 := by
    calc
      _ = ∑ i : I, u i * r i := invI.sum_comp _
      _ = 0 := hA
  by_cases hc : k = h * (b j)⁻¹
  · simp only [hc, ite_true]
    simpa only [mul_comm] using
      sum_tensor_dot (v (invJ j)) (z j) (fun i => u (invI i)) (fun i => r (invI i)) hAinv
  · simp [hc]

/-- The remaining corner pair uses the same common inverse permutation on B. -/
theorem overlap_x11_z01 (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (h k : G) (u r : I → F2) (v z : J → F2)
    (hB : (∑ j : J, v j * z j) = 0) :
    overlap (x11 a b invI invJ h u v) (z01 b invJ k r z) = 0 := by
  unfold overlap
  simp only [x11, z01]
  simp_rw [sum_at_corner]
  have hprod (i : I) (j : J) :
      (a i)⁻¹ * h * (b j)⁻¹ * b j = (a i)⁻¹ * h := by group
  simp only [hprod]
  apply Finset.sum_eq_zero
  intro i _
  have hBinv : (∑ j : J, v (invJ j) * z (invJ j)) = 0 := by
    calc
      _ = ∑ j : J, v j * z j := invJ.sum_comp _
      _ = 0 := hB
  by_cases hc : k = (a i)⁻¹ * h
  · simp only [hc, ite_true]
    exact sum_tensor_dot (u (invI i)) (r i) (fun j => v (invJ j)) (fun j => z (invJ j)) hBinv
  · simp [hc]

omit [Group G] [DecidableEq G] in
/-- The overlap is the ordinary finite face-coordinate dot product. -/
theorem face_dot_eq_overlap (p q : Face G I J → F2) :
    (∑ f : Face G I J, p f * q f) = overlap p q := by
  unfold overlap
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

section LocalRows

variable {U V R Z : Type*}

def xEntry (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (x : Bool × G × U × V) : Face G I J → F2 :=
  if x.1 then x11 a b invI invJ x.2.1 (u x.2.2.1) (v x.2.2.2)
  else x00 x.2.1 (u x.2.2.1) (v x.2.2.2)

def zEntry (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (r : R → I → F2) (z : Z → J → F2)
    (y : Bool × G × R × Z) : Face G I J → F2 :=
  if y.1 then z01 b invJ y.2.1 (r y.2.2.1) (z y.2.2.2)
  else z10 a invI y.2.1 (r y.2.2.1) (z y.2.2.2)

/-- Orthogonality of the actual four-corner seed matrices follows from local
primal/dual orthogonality. Expansion is irrelevant to this algebraic proof. -/
theorem seed_entries_orthogonal
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (y : Bool × G × R × Z) :
    (∑ f : Face G I J,
      xEntry a b invI invJ u v x f * zEntry a b invI invJ r z y f) = 0 := by
  rw [face_dot_eq_overlap]
  rcases x with ⟨cx, h, ui, vi⟩
  rcases y with ⟨cy, k, ri, zi⟩
  cases cx <;> cases cy
  · exact overlap_x00_z10 a invI h k (u ui) (r ri) (v vi) (z zi) (hB vi zi)
  · exact overlap_x00_z01 b invJ h k (u ui) (r ri) (v vi) (z zi) (hA ui ri)
  · exact overlap_x11_z10 a b invI invJ h k (u ui) (r ri) (v vi) (z zi) (hA ui ri)
  · exact overlap_x11_z01 a b invI invJ h k (u ui) (r ri) (v vi) (z zi) (hB vi zi)

/-- Physical face coordinates are merely reindexed into the fixed Pauli type. -/
noncomputable def faceVector (w : Face G I J → F2) :
    Fin (Fintype.card (Face G I J)) → F2 :=
  fun q => w ((Fintype.equivFin (Face G I J)).symm q)

omit [Group G] [DecidableEq G] in
theorem faceVector_dot (p q : Face G I J → F2) :
    (∑ k : Fin (Fintype.card (Face G I J)), faceVector p k * faceVector q k) =
      ∑ f : Face G I J, p f * q f :=
  (Fintype.equivFin (Face G I J)).symm.sum_comp (fun f => p f * q f)

noncomputable def generator
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2) :
    Sum (Bool × G × U × V) (Bool × G × R × Z) →
      Pauli (Fintype.card (Face G I J))
  | Sum.inl x => (faceVector (xEntry a b invI invJ u v x), 0)
  | Sum.inr y => (0, faceVector (zEntry a b invI invJ r z y))

theorem generators_commute
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) :
    ∀ x y, symplectic (generator a b invI invJ u v r z x)
      (generator a b invI invJ u v r z y) = 0 := by
  have horth (x : Bool × G × U × V) (y : Bool × G × R × Z) :
      (∑ k : Fin (Fintype.card (Face G I J)),
        faceVector (xEntry a b invI invJ u v x) k *
          faceVector (zEntry a b invI invJ r z y) k) = 0 := by
    rw [faceVector_dot]
    exact seed_entries_orthogonal a b invI invJ u v r z hA hB x y
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => simp [generator, symplectic]
    | inr y => simpa [generator, symplectic] using horth x y
  | inr x =>
    cases y with
    | inl y =>
      simpa [generator, symplectic, mul_comm, Finset.sum_neg_distrib] using
        congrArg Neg.neg (horth y x)
    | inr y => simp [generator, symplectic]

/-- The manuscript's actual seed stabilizer space, with proved commutation.
This construction does not assert the still-unformalized GK distance theorem. -/
noncomputable def code
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) :
    BinaryStabilizer (Fintype.card (Face G I J)) :=
  BinaryStabilizer.ofCommutingRows (generator a b invI invJ u v r z)
    (generators_commute a b invI invJ u v r z hA hB)

/-- Every original seed row is retained in the full generating presentation. -/
noncomputable def presentation [Fintype U] [Fintype V] [Fintype R] [Fintype Z]
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) :
    GeneratingPresentation (code a b invI invJ u v r z hA hB) :=
  BinaryStabilizer.ofCommutingRowsPresentation (generator a b invI invJ u v r z)
    (generators_commute a b invI invJ u v r z hA hB)

end LocalRows

omit [Group G] [DecidableEq G] in
/-- The exact manuscript seed qubit count, before any asymptotic input. -/
theorem face_card : Fintype.card (Face G I J) =
    Fintype.card G * Fintype.card I * Fintype.card J := by
  simp [Face, mul_assoc]

omit [Group G] [DecidableEq G] in
/-- The exact number of named seed rows, before any rank estimate. -/
theorem generator_card {U V R Z : Type*}
    [Fintype U] [Fintype V] [Fintype R] [Fintype Z] :
    Fintype.card (Sum (Bool × G × U × V) (Bool × G × R × Z)) =
      2 * Fintype.card G * Fintype.card U * Fintype.card V +
      2 * Fintype.card G * Fintype.card R * Fintype.card Z := by
  simp [mul_assoc]
end FractionalDimension.TannerSeed
