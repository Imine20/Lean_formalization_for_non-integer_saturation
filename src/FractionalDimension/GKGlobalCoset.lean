import FractionalDimension.GKGlobalArrays

namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- The four actual arrays are stored in their shared X-corner coordinates:
C1,R1 at 00, C0,R0 at 11. This makes a simultaneous tensor transfer literal. -/
structure GlobalData (G I J : Type*) where
  c00 : G → I → J → F2
  r00 : G → I → J → F2
  c11 : G → I → J → F2
  r11 : G → I → J → F2

def flatten00 (c : G → I → J → F2) : Face G I J → F2 := fun f => c f.1 f.2.1 f.2.2

def flatten11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (c : G → I → J → F2) : Face G I J → F2 :=
  fun f => c (a f.2.1 * f.1 * b f.2.2) (invI f.2.1) (invJ f.2.2)

def GlobalData.word (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (d : GlobalData G I J) : Face G I J → F2 :=
  flatten11 a b invI invJ d.c11 + flatten00 d.r00

/-- Compatibility is an equality of physical occurrence arrays, not a norm or
distance hypothesis. -/
def GlobalData.Compatible (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) : Prop :=
  (∀ h, d.c00 h ∈ colSpace CA ∧ d.r00 h ∈ rowSpace CB ∧
    d.c11 h ∈ colSpace CA ∧ d.r11 h ∈ rowSpace CB) ∧
  d.word a b invI invJ = flatten00 d.c00 + flatten11 a b invI invJ d.r11

noncomputable def GlobalData.norm (d : GlobalData G I J) : ℕ :=
  (∑ h, (nonzeroCols (d.c00 h) + nonzeroRows (d.r00 h))) +
  (∑ h, (nonzeroCols (d.c11 h) + nonzeroRows (d.r11 h)))

/-- Genuine minimization domain: compatible decompositions of actual pure-X
stabilizer translates, for the specified BinaryStabilizer itself. -/
def GlobalData.InCoset (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (S : BinaryStabilizer (Fintype.card (Face G I J))) (w : Face G I J → F2)
    (d : GlobalData G I J) : Prop :=
  d.Compatible a b invI invJ CA CB ∧
  (faceVector (d.word a b invI invJ - w),0) ∈ S.stabilizer

/-- A minimum over the actual joint domain exists whenever that domain is
nonempty. Nonemptiness from the actual centralizer is proved separately. -/
theorem global_exists_coset_minimum (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (S : BinaryStabilizer (Fintype.card (Face G I J))) (w : Face G I J → F2)
    (hex : ∃ d : GlobalData G I J, d.InCoset a b invI invJ CA CB S w) :
    ∃ d : GlobalData G I J, d.InCoset a b invI invJ CA CB S w ∧
      ∀ e : GlobalData G I J, e.InCoset a b invI invJ CA CB S w → d.norm ≤ e.norm := by
  classical
  let P : ℕ → Prop := fun n => ∃ d : GlobalData G I J,
    d.InCoset a b invI invJ CA CB S w ∧ d.norm = n
  have hp : ∃ n, P n := by obtain ⟨d,hd⟩ := hex; exact ⟨_,d,hd,rfl⟩
  obtain ⟨d,hd,hn⟩ := Nat.find_spec hp
  refine ⟨d,hd,?_⟩
  intro e he
  rw [hn]
  exact Nat.find_min' hp ⟨e,he,rfl⟩

/-- The concrete global assembly from the two original Z-corner families. -/
def assembleGlobal (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (c10 r10 c01 r01 : G → I → J → F2) : GlobalData G I J where
  c00 := view00 (global01 b invJ c01)
  r00 := view00 (global10 a invI r10)
  c11 := view11 a b invI invJ (global10 a invI c10)
  r11 := view11 a b invI invJ (global01 b invJ r01)

@[simp] theorem flatten00_view (w : Face G I J → F2) : flatten00 (view00 w) = w := rfl
@[simp] theorem flatten11_view (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (w : Face G I J → F2) : flatten11 a b invI invJ (view11 a b invI invJ w) = w := by
  funext f; simp [flatten11, view11, mul_assoc]

/-- The constructed global arrays are compatible and represent exactly w. -/
theorem assembleGlobal_spec (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (w : Face G I J → F2) (c10 r10 c01 r01 : G → I → J → F2)
    (h10 : ∀ h, c10 h ∈ colSpace CA ∧ r10 h ∈ rowSpace CB ∧ view10 a invI w h = c10 h + r10 h)
    (h01 : ∀ h, c01 h ∈ colSpace CA ∧ r01 h ∈ rowSpace CB ∧ view01 b invJ w h = c01 h + r01 h) :
    (assembleGlobal a b invI invJ c10 r10 c01 r01).Compatible a b invI invJ CA CB ∧
    (assembleGlobal a b invI invJ c10 r10 c01 r01).word a b invI invJ = w := by
  have hw : (assembleGlobal a b invI invJ c10 r10 c01 r01).word a b invI invJ = w := by
    simpa [GlobalData.word, assembleGlobal] using global_reconstruct10 a invI w c10 r10 (fun h => (h10 h).2.2)
  refine ⟨⟨?_,?_⟩,hw⟩
  · intro h
    exact ⟨global01_col00 b invJ c01 CA (fun h => (h01 h).1) h,
      global10_row00 a invI r10 CB (fun h => (h10 h).2.1) h,
      global10_col11 a b invI invJ c10 CA (fun h => (h10 h).1) h,
      global01_row11 a b invI invJ r01 CB (fun h => (h01 h).2.1) h⟩
  · rw [hw]
    simpa [assembleGlobal] using (global_reconstruct01 b invJ w c01 r01 (fun h => (h01 h).2.2)).symm

/-- Nonempty minimization domain follows from actual supplied-row centralizer
membership and explicit dual spanning; no good decomposition is assumed. -/
theorem global_coset_nonempty_of_centralizer
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (w : Face G I J → F2)
    (hw : (faceVector w,0) ∈ (code a b invI invJ u v r z hA hB).centralizer) :
    ∃ d : GlobalData G I J, d.InCoset a b invI invJ CA CB
      (code a b invI invJ u v r z hA hB) w := by
  classical
  obtain ⟨h10,h01⟩ := seed_pureX_local_sum_of_spanning a b invI invJ u v r z hA hB CA CB hr hz w hw
  choose c10 r10 hm10 using fun h => exists_minimal_decomposition CA CB _ (h10 h)
  choose c01 r01 hm01 using fun h => exists_minimal_decomposition CA CB _ (h01 h)
  obtain ⟨hc,he⟩ := assembleGlobal_spec a b invI invJ CA CB w c10 r10 c01 r01
    (fun h => ⟨(hm10 h).1,(hm10 h).2.1,(hm10 h).2.2.1⟩)
    (fun h => ⟨(hm01 h).1,(hm01 h).2.1,(hm01 h).2.2.1⟩)
  refine ⟨_,hc,?_⟩
  rw [he, sub_self]
  change (0 : Pauli _) ∈ _
  exact Submodule.zero_mem _
end
end FractionalDimension.GKDistance
