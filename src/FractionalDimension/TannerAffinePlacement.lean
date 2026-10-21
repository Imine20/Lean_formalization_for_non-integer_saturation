import FractionalDimension.CongruenceRouter
import FractionalDimension.Subdivision

set_option backward.isDefEq.respectTransparency false

/-!
# The manuscript's four affine Tanner-square maps

Mixed-parity source data maps to odd-odd carrier-cell centers. The four
triangles cover every actual cell center, including near the boundary.
Each affine half is injective; these are the maps used for physical QSite.
-/

namespace FractionalDimension.TannerPlacement

open CarrierGeometry Subdivision

inductive Side where
  | bottom | left | top | right
  deriving DecidableEq, Fintype

def affine (side : Side) (L u v : ℕ) : ℕ × ℕ :=
  match side with
  | .bottom => (u+v, coordinateGap u v)
  | .left => (coordinateGap u v, u+v)
  | .top => (2*L-u-v, 2*L-coordinateGap u v)
  | .right => (2*L-coordinateGap u v, 2*L-u-v)

theorem affine_bounds (side : Side) (L u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    (affine side L u v).1 ≤ 2*L ∧ (affine side L u v).2 ≤ 2*L := by
  cases side <;> dsimp [affine,coordinateGap] <;> omega

/-- Actual mixed-parity data lies at odd-odd target centers for every side. -/
theorem affine_mixed_parity (side : Side) (L u v : ℕ)
    (hu : u ≤ L) (hv : v ≤ L) (hmix : (u+v)%2 = 1) :
    (affine side L u v).1 % 2 = 1 ∧ (affine side L u v).2 % 2 = 1 := by
  cases side <;> dsimp [affine,coordinateGap] <;> omega

/-- Every coarse cell has an actual mixed-parity inverse under one of the four
source triangles. These are integer source data coordinates, not added qubits. -/
theorem affine_covers_cell_center (L a b : ℕ) (ha : a < L) (hb : b < L) :
    ∃ side : Side, ∃ u v : ℕ,
      u ≤ L ∧ v ≤ L ∧ (u+v)%2 = 1 ∧
        affine side L u v = (2*a+1,2*b+1) := by
  by_cases hsum : a+b+1 ≤ L
  · by_cases hab : b ≤ a
    · refine ⟨.bottom,a+b+1,a-b,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> dsimp [affine,coordinateGap] <;> omega
    · refine ⟨.left,a+b+1,b-a,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> dsimp [affine,coordinateGap] <;> omega
  · by_cases hab : a ≤ b
    · refine ⟨.top,2*L-a-b-1,b-a,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> dsimp [affine,coordinateGap] <;> omega
    · refine ⟨.right,2*L-a-b-1,a-b,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> dsimp [affine,coordinateGap] <;> omega

/-- On each directed triangular half, the affine map is injective. -/
theorem affine_injective_upper (side : Side) (L u v u' v' : ℕ)
    (hu : u ≤ L) (hv : v ≤ L) (hu' : u' ≤ L) (hv' : v' ≤ L)
    (horder : v ≤ u) (horder' : v' ≤ u')
    (heq : affine side L u v = affine side L u' v') : u = u' ∧ v = v' := by
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  cases side <;> dsimp [affine,coordinateGap] at hx hy <;> omega

theorem affine_swap (side : Side) (L u v : ℕ) :
    affine side L u v = affine side L v u := by
  cases side <;> simp [affine, coordinateGap_comm, Nat.add_comm] <;> omega

theorem affine_injective_lower (side : Side) (L u v u' v' : ℕ)
    (hu : u ≤ L) (hv : v ≤ L) (hu' : u' ≤ L) (hv' : v' ≤ L)
    (horder : u ≤ v) (horder' : u' ≤ v')
    (heq : affine side L u v = affine side L u' v') : u = u' ∧ v = v' := by
  have hs : affine side L v u = affine side L v' u' := by
    rw [← affine_swap side L u v, ← affine_swap side L u' v']
    exact heq
  have h := affine_injective_upper side L v u v' u' hv hu hv' hu' horder horder' hs
  exact ⟨h.2,h.1⟩

/-- A mixed-parity grid vertex is an actual physical data qubit in the
original quotient QSite, rather than a separately padded carrier point. -/
def faceDataSite {X Q Z F : Type*} (C : TannerSquares X Q Z F) (L : ℕ)
    (hLodd : L%2=1) (f : F) (p : Grid L) (hmix : (p.1.val+p.2.val)%2=1) :
    QSite C L :=
  ⟨site C L (.face f p), by
    rw [level_face_site C L hLodd]
    unfold gridLevel
    split_ifs <;> omega⟩

/-- Concrete affine inverse points are represented in the actual physical
Tanner subdivision data type. -/
theorem affine_cell_center_has_QSite {X Q Z F : Type*}
    (C : TannerSquares X Q Z F) (L : ℕ) (hLodd : L%2=1) (f : F)
    (a b : ℕ) (ha : a<L) (hb : b<L) :
    ∃ side : Side, ∃ p : Grid L, ∃ q : QSite C L,
      q.val = site C L (.face f p) ∧
        affine side L p.1.val p.2.val = (2*a+1,2*b+1) := by
  obtain ⟨side,u,v,hu,hv,hmix,hcenter⟩ := affine_covers_cell_center L a b ha hb
  let p : Grid L := (⟨u,by omega⟩,⟨v,by omega⟩)
  exact ⟨side,p,faceDataSite C L hLodd f p hmix,rfl,hcenter⟩


noncomputable def affinePreimage (side : Side) (L : ℕ) (target : ℕ × ℕ) : Finset (Grid L) := by
  classical
  exact Finset.univ.filter (fun p => affine side L p.1.val p.2.val = target)

/-- Even before choosing a directed half, every target coordinate has at most
two actual Tanner-grid preimages. This is uniform in the subdivision size. -/
theorem affinePreimage_card_le_two (side : Side) (L : ℕ) (target : ℕ × ℕ) :
    (affinePreimage side L target).card ≤ 2 := by
  classical
  let f : Grid L → Bool := fun p => decide (p.2.val ≤ p.1.val)
  have hinj : (affinePreimage side L target : Set (Grid L)).InjOn f := by
    intro p hp q hq hflag
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have hmap : affine side L p.1.val p.2.val = affine side L q.1.val q.2.val := hp'.trans hq'.symm
    have hpu := p.1.isLt
    have hpv := p.2.isLt
    have hqu := q.1.isLt
    have hqv := q.2.isLt
    have hvals : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
      by_cases hpord : p.2.val ≤ p.1.val
      · by_cases hqord : q.2.val ≤ q.1.val
        · exact affine_injective_upper side L _ _ _ _ (by omega) (by omega)
            (by omega) (by omega) hpord hqord hmap
        · have hfp : p.2 ≤ p.1 := hpord
          have hfq : ¬ q.2 ≤ q.1 := hqord
          simp [f,hfp,hfq] at hflag
      · by_cases hqord : q.2.val ≤ q.1.val
        · have hfp : ¬ p.2 ≤ p.1 := hpord
          have hfq : q.2 ≤ q.1 := hqord
          simp [f,hfp,hfq] at hflag
        · exact affine_injective_lower side L _ _ _ _ (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hmap
    apply Prod.ext
    · exact Fin.ext hvals.1
    · exact Fin.ext hvals.2
  have hc := Finset.card_le_card_of_injOn f (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Finset.card_univ, Fintype.card_bool] using hc
end FractionalDimension.TannerPlacement

#print axioms FractionalDimension.TannerPlacement.affine_mixed_parity
#print axioms FractionalDimension.TannerPlacement.affine_covers_cell_center
#print axioms FractionalDimension.TannerPlacement.affine_injective_upper
#print axioms FractionalDimension.TannerPlacement.affine_injective_lower
#print axioms FractionalDimension.TannerPlacement.affine_cell_center_has_QSite
#print axioms FractionalDimension.TannerPlacement.affinePreimage_card_le_two
