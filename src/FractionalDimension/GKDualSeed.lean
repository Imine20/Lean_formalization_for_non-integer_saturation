import FractionalDimension.GKDualGeometry
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]
theorem dualOrthA (p : I ≃ I) (u : U → I → F2) (r : R → I → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0) :
    ∀ ri ui, (∑ i, r ri (p i) * u ui (p i)) = 0 := by
  intro ri ui
  rw [p.sum_comp (fun i => r ri i * u ui i)]
  simpa only [mul_comm] using hA ui ri

theorem dualOrthB (v : V → J → F2) (z : Z → J → F2)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) :
    ∀ zi vi, (∑ j, z zi j * v vi j) = 0 := by
  intro zi vi; simpa only [mul_comm] using hB vi zi

noncomputable def dualSeed (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) :=
  code (fun i => (a i)⁻¹) b p q (fun k i => r k (p i)) z (fun k i => u k (p i)) v
    (dualOrthA p u r hA) (dualOrthB v z hB)

theorem dualPauli_pair (a : I → G) (x z x' z' : Face G I J → F2)
    (hx : x' ∘ dualFace a = z) (hz : z' ∘ dualFace a = x) :
    dualPauli a (faceVector x,faceVector z) = (faceVector x',faceVector z') := by
  rw [dualPauli_face]
  have h1 : z ∘ (dualFace a).symm = x' := by
    funext f; simpa using (congrFun hx ((dualFace a).symm f)).symm
  have h2 : x ∘ (dualFace a).symm = z' := by
    funext f; simpa using (congrFun hz ((dualFace a).symm f)).symm
  rw [h1,h2]

theorem dualGenerator (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (s : Sum (Bool × G × U × V) (Bool × G × R × Z)) :
    dualPauli a (generator a b p q u v r z s) =
      generator (fun i => (a i)⁻¹) b p q (fun k i => r k (p i)) z (fun k i => u k (p i)) v
        (s.swap) := by
  cases s with
  | inl s =>
    rcases s with ⟨c,h,ui,vi⟩
    cases c
    · apply dualPauli_pair a _ 0 0 _ rfl
      exact dual_z10 a p hp h (u ui) (v vi)
    · apply dualPauli_pair a _ 0 0 _ rfl
      exact dual_z01 a b p q h (u ui) (v vi)
  | inr s =>
    rcases s with ⟨c,h,ri,zi⟩
    cases c
    · apply dualPauli_pair a 0 _ _ 0 _ rfl
      exact dual_x00 a p h (r ri) (z zi)
    · apply dualPauli_pair a 0 _ _ 0 _ rfl
      exact dual_x11 a b p q hp h (r ri) (z zi)

theorem dual_stabilizer (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) :
    (code a b p q u v r z hA hB).stabilizer.map (dualPauli a).toLinearMap =
      (dualSeed a b p q u v r z hA hB).stabilizer := by
  change (Submodule.span F2 (Set.range _)).map _ = Submodule.span F2 (Set.range _)
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨s,rfl⟩,rfl⟩
    exact ⟨s.swap, (dualGenerator a b p q hp u v r z s).symm⟩
  · rintro ⟨s,rfl⟩
    refine ⟨generator a b p q u v r z s.swap,⟨s.swap,rfl⟩,?_⟩
    simpa using dualGenerator a b p q hp u v r z s.swap

theorem dual_stabilizer_iff (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) (x : Pauli (Fintype.card (Face G I J))) :
    dualPauli a x ∈ (dualSeed a b p q u v r z hA hB).stabilizer ↔
      x ∈ (code a b p q u v r z hA hB).stabilizer := by
  rw [← dual_stabilizer a b p q hp u v r z hA hB]
  constructor
  · rintro ⟨y,hy,he⟩; exact (dualPauli a).injective he ▸ hy
  · intro hx; exact ⟨x,hx,rfl⟩

theorem dual_centralizer_iff (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) (x : Pauli (Fintype.card (Face G I J))) :
    dualPauli a x ∈ (dualSeed a b p q u v r z hA hB).centralizer ↔
      x ∈ (code a b p q u v r z hA hB).centralizer := by
  constructor
  · intro hx s hs
    have hh := hx (dualPauli a s) ((dual_stabilizer_iff a b p q hp u v r z hA hB s).mpr hs)
    rw [dualPauli_symplectic] at hh
    exact neg_eq_zero.mp hh
  · intro hx s hs
    obtain ⟨t,rfl⟩ := (dualPauli a).surjective s
    rw [dual_stabilizer_iff a b p q hp u v r z hA hB] at hs
    rw [dualPauli_symplectic, hx t hs, neg_zero]

theorem dual_logical_iff (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hp : ∀ i, p (p i) = i)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0) (x : Pauli (Fintype.card (Face G I J))) :
    (dualSeed a b p q u v r z hA hB).Logical (dualPauli a x) ↔
      (code a b p q u v r z hA hB).Logical x := by
  change (_ ∈ (dualSeed a b p q u v r z hA hB).centralizer ∧ _) ↔ (_ ∈ (code a b p q u v r z hA hB).centralizer ∧ _)
  rw [dual_centralizer_iff a b p q hp u v r z hA hB,dual_stabilizer_iff a b p q hp u v r z hA hB]
end
end FractionalDimension.GKDistance
