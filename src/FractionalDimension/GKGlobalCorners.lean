import FractionalDimension.GKGlobalDensity
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

@[simp] theorem global10_of_view (a : I → G) (invI : I ≃ I) (w : Face G I J → F2) :
    global10 a invI (view10 a invI w) = w := by
  ext f; simp [global10, view10, mul_assoc]
@[simp] theorem global01_of_view (b : J → G) (invJ : J ≃ J) (w : Face G I J → F2) :
    global01 b invJ (view01 b invJ w) = w := by
  ext f; simp [global01, view01, mul_assoc]
@[simp] theorem view11_flatten11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (c : G → I → J → F2) : view11 a b invI invJ (flatten11 a b invI invJ c) = c := by
  funext h i j; simp [flatten11, view11, mul_assoc]

/-- Shared-line identities recover the original local decompositions without
permuting any CA or CB codeword coordinates. -/
theorem global_original_corners (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b invI invJ CA CB) :
    (∀ h, view10 a invI (flatten11 a b invI invJ d.c11) h ∈ colSpace CA ∧
      view10 a invI (flatten00 d.r00) h ∈ rowSpace CB ∧
      view10 a invI (d.word a b invI invJ) h =
        view10 a invI (flatten11 a b invI invJ d.c11) h + view10 a invI (flatten00 d.r00) h) ∧
    (∀ h, view01 b invJ (flatten00 d.c00) h ∈ colSpace CA ∧
      view01 b invJ (flatten11 a b invI invJ d.r11) h ∈ rowSpace CB ∧
      view01 b invJ (d.word a b invI invJ) h =
        view01 b invJ (flatten00 d.c00) h + view01 b invJ (flatten11 a b invI invJ d.r11) h) := by
  constructor
  · intro h
    refine ⟨?_,?_,rfl⟩
    · intro j
      convert (hd.1 (h * b j)).2.2.1 (invJ j) using 1
      funext i; simp [view10, flatten11, mul_assoc]
    · intro i
      exact (hd.1 ((a (invI.symm i))⁻¹ * h)).2.1 (invI.symm i)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j
      exact (hd.1 (h * (b (invJ.symm j))⁻¹)).1 (invJ.symm j)
    · intro i
      convert (hd.1 (a i * h)).2.2.2 (invI i) using 1
      funext j; simp [view01, flatten11, mul_assoc]
    · rw [hd.2]; rfl

/-- Reassembly of the original corner decompositions gives the same four
physical arrays, not merely a representative with the same weight. -/
theorem global_original_roundtrip (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (d : GlobalData G I J) :
    assembleGlobal a b invI invJ
      (view10 a invI (flatten11 a b invI invJ d.c11)) (view10 a invI (flatten00 d.r00))
      (view01 b invJ (flatten00 d.c00)) (view01 b invJ (flatten11 a b invI invJ d.r11)) = d := by
  cases d
  simp only [assembleGlobal, global01_of_view, global10_of_view, view11_flatten11]
  rfl

theorem global_original_norm (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (d : GlobalData G I J) :
    d.norm =
      (∑ h, (nonzeroCols (view10 a invI (flatten11 a b invI invJ d.c11) h) +
        nonzeroRows (view10 a invI (flatten00 d.r00) h))) +
      (∑ h, (nonzeroCols (view01 b invJ (flatten00 d.c00) h) +
        nonzeroRows (view01 b invJ (flatten11 a b invI invJ d.r11) h))) := by
  have he := global_assemble_norm a b invI invJ
    (view10 a invI (flatten11 a b invI invJ d.c11)) (view10 a invI (flatten00 d.r00))
    (view01 b invJ (flatten00 d.c00)) (view01 b invJ (flatten11 a b invI invJ d.r11))
  rwa [global_original_roundtrip] at he

/-- Original 10-corner minimality is forced by the same global minimum,
using an actual fixed-word reassembly as its competitor. -/
theorem global_coset_minimal10 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (S : BinaryStabilizer (Fintype.card (Face G I J))) (w : Face G I J → F2)
    (d : GlobalData G I J) (hd : d.InCoset a b invI invJ CA CB S w)
    (hm : ∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB S w → d.norm ≤ e.norm) (h : G) :
    MinimalDecomposition CA CB (view10 a invI (d.word a b invI invJ) h)
      (view10 a invI (flatten11 a b invI invJ d.c11) h) (view10 a invI (flatten00 d.r00) h) := by
  classical
  obtain ⟨h10,h01⟩ := global_original_corners a b invI invJ CA CB d hd.1
  refine ⟨(h10 h).1,(h10 h).2.1,(h10 h).2.2,?_⟩
  intro c hc r hr he
  let c10 := view10 a invI (flatten11 a b invI invJ d.c11)
  let r10 := view10 a invI (flatten00 d.r00)
  let c01 := view01 b invJ (flatten00 d.c00)
  let r01 := view01 b invJ (flatten11 a b invI invJ d.r11)
  let e := assembleGlobal a b invI invJ (Function.update c10 h c) (Function.update r10 h r) c01 r01
  have he10 : ∀ g, Function.update c10 h c g ∈ colSpace CA ∧
      Function.update r10 h r g ∈ rowSpace CB ∧ view10 a invI (d.word a b invI invJ) g =
      Function.update c10 h c g + Function.update r10 h r g := by
    intro g
    by_cases hg : g = h
    · subst g; simpa using ⟨hc,hr,he⟩
    · simpa [Function.update, hg, c10, r10] using h10 g
  obtain ⟨hec,hew⟩ := assembleGlobal_spec a b invI invJ CA CB (d.word a b invI invJ)
    (Function.update c10 h c) (Function.update r10 h r) c01 r01 he10 h01
  have hi : e.InCoset a b invI invJ CA CB S w := ⟨hec,by rw [hew]; exact hd.2⟩
  have hmin := hm e hi
  have hn := global_assemble_norm a b invI invJ (Function.update c10 h c) (Function.update r10 h r) c01 r01
  have ho := global_original_norm a b invI invJ d
  have hu := global_line_update_sum c10 r10 h c r
  change e.norm = _ at hn
  change d.norm = (∑ g, (nonzeroCols (c10 g) + nonzeroRows (r10 g))) +
    (∑ g, (nonzeroCols (c01 g) + nonzeroRows (r01 g))) at ho
  change nonzeroCols (c10 h) + nonzeroRows (r10 h) ≤ nonzeroCols c + nonzeroRows r
  omega
theorem global_coset_minimal01 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (S : BinaryStabilizer (Fintype.card (Face G I J))) (w : Face G I J → F2)
    (d : GlobalData G I J) (hd : d.InCoset a b invI invJ CA CB S w)
    (hm : ∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB S w → d.norm ≤ e.norm) (h : G) :
    MinimalDecomposition CA CB (view01 b invJ (d.word a b invI invJ) h)
      (view01 b invJ (flatten00 d.c00) h) (view01 b invJ (flatten11 a b invI invJ d.r11) h) := by
  classical
  obtain ⟨h10,h01⟩ := global_original_corners a b invI invJ CA CB d hd.1
  refine ⟨(h01 h).1,(h01 h).2.1,(h01 h).2.2,?_⟩
  intro c hc r hr he
  let c10 := view10 a invI (flatten11 a b invI invJ d.c11)
  let r10 := view10 a invI (flatten00 d.r00)
  let c01 := view01 b invJ (flatten00 d.c00)
  let r01 := view01 b invJ (flatten11 a b invI invJ d.r11)
  let e := assembleGlobal a b invI invJ c10 r10 (Function.update c01 h c) (Function.update r01 h r)
  have he01 : ∀ g, Function.update c01 h c g ∈ colSpace CA ∧
      Function.update r01 h r g ∈ rowSpace CB ∧ view01 b invJ (d.word a b invI invJ) g =
      Function.update c01 h c g + Function.update r01 h r g := by
    intro g
    by_cases hg : g = h
    · subst g; simpa using ⟨hc,hr,he⟩
    · simpa [Function.update, hg, c01, r01] using h01 g
  obtain ⟨hec,hew⟩ := assembleGlobal_spec a b invI invJ CA CB (d.word a b invI invJ)
    c10 r10 (Function.update c01 h c) (Function.update r01 h r) h10 he01
  have hi : e.InCoset a b invI invJ CA CB S w := ⟨hec,by rw [hew]; exact hd.2⟩
  have hmin := hm e hi
  have hn := global_assemble_norm a b invI invJ c10 r10 (Function.update c01 h c) (Function.update r01 h r)
  have ho := global_original_norm a b invI invJ d
  have hu := global_line_update_sum c01 r01 h c r
  change e.norm = _ at hn
  change d.norm = (∑ g, (nonzeroCols (c10 g) + nonzeroRows (r10 g))) +
    (∑ g, (nonzeroCols (c01 g) + nonzeroRows (r01 g))) at ho
  change nonzeroCols (c01 h) + nonzeroRows (r01 h) ≤ nonzeroCols c + nonzeroRows r
  omega
end
end FractionalDimension.GKDistance
