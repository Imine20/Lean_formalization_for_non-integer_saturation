import FractionalDimension.CarrierVertices
import FractionalDimension.CarrierDigitRouting
import FractionalDimension.MetricTransport

set_option backward.isDefEq.respectTransparency false

/-! Literal refined carrier vertices and unit edges. Refined gates occur only
at twice an actual coarse gate. All walks below are constructed in this graph. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section

variable {H : Type*} {b : ℕ} {js : List ℕ}

def RefinedGate (js : List ℕ) (i : Fin js.length) (T : ℕ) : Prop :=
  ∃ t : ℕ, GateAt js i t ∧ T = 2*t

theorem refinedGate_twice (js : List ℕ) (i : Fin js.length) (t : ℕ) :
    RefinedGate js i (2*t) ↔ GateAt js i t := by
  constructor
  · rintro ⟨u,hu,he⟩
    have h : u=t := by omega
    simpa only [h] using hu
  · intro ht
    exact ⟨t,ht,rfl⟩

theorem not_refinedGate_odd (js : List ℕ) (i : Fin js.length) (t : ℕ) :
    ¬ RefinedGate js i (2*t+1) := by
  rintro ⟨u,_,he⟩
  omega

def RefinedCompatible (js : List ℕ) (e : H ≃ DigitWord b js.length)
    (g h : H) (X Y : ℕ) : Prop :=
  ∀ i, ¬ RefinedGate js i X → ¬ RefinedGate js i Y → e g i=e h i

theorem refinedCompatible_refl (e : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) :
    RefinedCompatible js e g g X Y := by
  intro i _ _
  rfl

theorem refinedCompatible_symm {e : H ≃ DigitWord b js.length} {g h : H} {X Y : ℕ}
    (hgh : RefinedCompatible js e g h X Y) : RefinedCompatible js e h g X Y := by
  intro i hx hy
  exact (hgh i hx hy).symm

theorem refinedCompatible_trans {e : H ≃ DigitWord b js.length} {g h k : H}
    {X Y : ℕ} (hgh : RefinedCompatible js e g h X Y)
    (hhk : RefinedCompatible js e h k X Y) : RefinedCompatible js e g k X Y := by
  intro i hx hy
  exact (hgh i hx hy).trans (hhk i hx hy)

abbrev RefinedRaw (H : Type*) (L : ℕ) := H × Fin (2*L+1) × Fin (2*L+1)

def refinedSetoid (js : List ℕ) (e : H ≃ DigitWord b js.length) :
    Setoid (RefinedRaw H js.prod) where
  r p q := p.2=q.2 ∧ RefinedCompatible js e p.1 q.1 p.2.1.val p.2.2.val
  iseqv := {
    refl := fun p => ⟨rfl,refinedCompatible_refl e p.1 _ _⟩
    symm := by
      rintro p q ⟨hc,hs⟩
      refine ⟨hc.symm,?_⟩
      simpa only [←hc] using refinedCompatible_symm hs
    trans := by
      rintro p q r ⟨hpq,hs⟩ ⟨hqr,ht⟩
      refine ⟨hpq.trans hqr,refinedCompatible_trans hs ?_⟩
      simpa only [hpq] using ht }

abbrev RefinedVertex (js : List ℕ) (e : H ≃ DigitWord b js.length) :=
  Quotient (refinedSetoid js e)

def refinedMk (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (2*js.prod+1)) : RefinedVertex js e :=
  Quotient.mk (refinedSetoid js e) (g,X,Y)

theorem refinedMk_eq_iff (e : H ≃ DigitWord b js.length) (g h : H)
    (X Y X' Y' : Fin (2*js.prod+1)) :
    refinedMk e g X Y=refinedMk e h X' Y' ↔
      X=X' ∧ Y=Y' ∧ RefinedCompatible js e g h X.val Y.val := by
  change Quotient.mk _ (g,X,Y)=Quotient.mk _ (h,X',Y') ↔ _
  rw [Quotient.eq]
  change ((X,Y)=(X',Y') ∧ RefinedCompatible js e g h X.val Y.val) ↔ _
  simp only [Prod.mk.injEq,and_assoc]

def UnitStep (X Y X' Y' : ℕ) : Prop :=
  ((X+1=X' ∨ X'+1=X) ∧ Y=Y') ∨ (X=X' ∧ (Y+1=Y' ∨ Y'+1=Y))

theorem unitStep_symm {X Y X' Y' : ℕ} (h : UnitStep X Y X' Y') :
    UnitStep X' Y' X Y := by
  unfold UnitStep at *
  omega

def refinedUnitGraph (js : List ℕ) (e : H ≃ DigitWord b js.length) :
    SimpleGraph (RefinedVertex js e) where
  Adj v w := ∃ g : H, ∃ X Y X' Y' : Fin (2*js.prod+1),
    refinedMk e g X Y=v ∧ refinedMk e g X' Y'=w ∧ UnitStep X.val Y.val X'.val Y'.val
  symm := by
    constructor
    rintro v w ⟨g,X,Y,X',Y',hv,hw,hs⟩
    exact ⟨g,X',Y',X,Y,hw,hv,unitStep_symm hs⟩
  loopless := by
    constructor
    rintro v ⟨g,X,Y,X',Y',hv,hw,hs⟩
    have he := (refinedMk_eq_iff e g g X Y X' Y').mp (hv.trans hw.symm)
    rcases he with ⟨rfl,rfl,_⟩
    unfold UnitStep at hs
    omega

theorem same_sheet_unit_adj (e : H ≃ DigitWord b js.length) (g : H)
    (X Y X' Y' : Fin (2*js.prod+1)) (h : UnitStep X.val Y.val X'.val Y'.val) :
    (refinedUnitGraph js e).Adj (refinedMk e g X Y) (refinedMk e g X' Y') :=
  ⟨g,X,Y,X',Y',rfl,rfl,h⟩

def oddX {L : ℕ} (c : Cell H L) : Fin (2*L+1) :=
  ⟨2*c.x.val+1,by have := c.x.isLt; omega⟩
def oddY {L : ℕ} (c : Cell H L) : Fin (2*L+1) :=
  ⟨2*c.y.val+1,by have := c.y.isLt; omega⟩
def twiceFin {L : ℕ} (X : Fin (L+1)) : Fin (2*L+1) :=
  ⟨2*X.val,by have := X.isLt; omega⟩

def center (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    RefinedVertex js e := refinedMk e c.sheet (oddX c) (oddY c)

theorem center_injective (e : H ≃ DigitWord b js.length) : Function.Injective (center e) := by
  intro c d he
  obtain ⟨hx,hy,hs⟩ := (refinedMk_eq_iff e c.sheet d.sheet (oddX c) (oddY c)
    (oddX d) (oddY d)).mp he
  have hcx : c.x=d.x := Fin.ext (by have := congrArg Fin.val hx; dsimp [oddX] at this; omega)
  have hcy : c.y=d.y := Fin.ext (by have := congrArg Fin.val hy; dsimp [oddY] at this; omega)
  have hg : c.sheet=d.sheet := by
    apply e.injective
    funext i
    exact hs i (not_refinedGate_odd js i c.x.val) (not_refinedGate_odd js i c.y.val)
  exact Cell.ext hg hcx hcy

def cornerPoint (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) : RefinedVertex js e := refinedMk e g (twiceFin X) (twiceFin Y)

theorem cornerPoint_eq_of_compatible (e : H ≃ DigitWord b js.length)
    {g h : H} (X Y : Fin (js.prod+1)) (hs : SheetCompatible js e g h X.val Y.val) :
    cornerPoint e g X Y=cornerPoint e h X Y := by
  apply (refinedMk_eq_iff e g h (twiceFin X) (twiceFin Y) (twiceFin X) (twiceFin Y)).mpr
  refine ⟨rfl,rfl,?_⟩
  intro i hx hy
  exact hs i (fun h => hx ((refinedGate_twice js i X.val).mpr h))
    (fun h => hy ((refinedGate_twice js i Y.val).mpr h))

theorem center_corner_walk (e : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (X Y : Fin (js.prod+1)) (hc : CornerOf c X.val Y.val) :
    ∃ w : (refinedUnitGraph js e).Walk (center e c) (cornerPoint e c.sheet X Y),
      w.length=2 := by
  obtain ⟨hxl,hxu,hyl,hyu⟩ := hc
  have hx : UnitStep (oddX c).val (oddY c).val (twiceFin X).val (oddY c).val := by
    apply Or.inl
    refine ⟨?_,rfl⟩
    dsimp [oddX,twiceFin]
    omega
  have hy : UnitStep (twiceFin X).val (oddY c).val (twiceFin X).val (twiceFin Y).val := by
    apply Or.inr
    refine ⟨rfl,?_⟩
    dsimp [oddY,twiceFin]
    omega
  refine ⟨SimpleGraph.Walk.cons (same_sheet_unit_adj e c.sheet _ _ _ _ hx)
    (SimpleGraph.Walk.cons (same_sheet_unit_adj e c.sheet _ _ _ _ hy) SimpleGraph.Walk.nil),?_⟩
  simp

theorem adjacent_centers_walk_four (e : H ≃ DigitWord b js.length)
    {c d : Cell H js.prod} (hcd : (cellGraph js e).Adj c d) :
    ∃ w : (refinedUnitGraph js e).Walk (center e c) (center e d), w.length=4 := by
  obtain ⟨_,v,⟨X,Y,hc,hcv⟩,⟨X',Y',hd,hdv⟩⟩ :=
    (cellGraph_adj_iff_common_vertex e c d).mp hcd
  obtain ⟨rfl,rfl,hs⟩ := (carrierVertexMk_eq_iff e c.sheet d.sheet X Y X' Y').mp
    (hcv.trans hdv.symm)
  obtain ⟨wc,hcl⟩ := center_corner_walk e c X Y hc
  obtain ⟨wd,hdl⟩ := center_corner_walk e d X Y hd
  have he := cornerPoint_eq_of_compatible e X Y hs
  refine ⟨(wc.copy rfl he).append wd.reverse,?_⟩
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.length_reverse,hcl,hdl]

theorem lift_cell_walk (e : H ≃ DigitWord b js.length) {c d : Cell H js.prod}
    (w : (cellGraph js e).Walk c d) :
    ∃ p : (refinedUnitGraph js e).Walk (center e c) (center e d), p.length=4*w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil,by simp⟩
  | cons h w ih =>
    obtain ⟨p,hp⟩ := adjacent_centers_walk_four e h
    obtain ⟨q,hq⟩ := ih
    refine ⟨p.append q,?_⟩
    simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,hp,hq]
    omega

theorem centers_reachable (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    [Nonempty H] (c d : Cell H S.length) :
    (refinedUnitGraph S.ratios e).Reachable (center e c) (center e d) := by
  obtain ⟨w⟩ := cellGraph_connected S e c d
  obtain ⟨p,_⟩ := lift_cell_walk e w
  exact ⟨p⟩

theorem center_distance_le_four (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    [Nonempty H] (c d : Cell H S.length) :
    (refinedUnitGraph S.ratios e).dist (center e c) (center e d) ≤
      4*(cellGraph S.ratios e).dist c d := by
  obtain ⟨w,hw⟩ := (cellGraph_connected S e).exists_walk_length_eq_dist c d
  obtain ⟨p,hp⟩ := lift_cell_walk e w
  calc
    _ ≤ p.length := SimpleGraph.dist_le p
    _ = _ := by rw [hp,hw]

end
end FractionalDimension.CarrierUnitMesh