import FractionalDimension.SubdivisionCommutation

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

abbrev FaceOccurrence (C : TannerSquares X Q Z F) (q : Q) :=
  {p : F×Fin 2 // qCorner C p.1 p.2=q}

theorem qCorner_x_incidence (C : TannerSquares X Q Z F) (f : F) (s : Fin 2) :
    C.HX (C.x f) (qCorner C f s)=1 := by
  fin_cases s
  · simpa only [qCorner,ite_true] using C.xq0 f
  · simpa [qCorner] using C.xq1 f

theorem qCorner_z_incidence (C : TannerSquares X Q Z F) (f : F) (s : Fin 2) :
    C.HZ (C.z f) (qCorner C f s)=1 := by
  fin_cases s
  · simpa only [qCorner,ite_true] using C.zq0 f
  · simpa [qCorner] using C.zq1 f

/-- Unique original path coverage makes the actual face/corner occurrence
inject into its original X and Z check pair. -/
theorem faceOccurrence_checkPair_injective (C : TannerSquares X Q Z F)
    (hpaths : ∀ x q z, C.HX x q=1 → C.HZ z q=1 →
      ∃! p : F×Fin 2, PathMatch C x q z p) (q : Q) :
    Function.Injective (fun p : FaceOccurrence C q => (C.x p.val.1,C.z p.val.1)) := by
  intro p t heq
  have hx : C.HX (C.x p.val.1) q=1 := by
    exact (congrArg (C.HX (C.x p.val.1)) p.property).symm.trans
      (qCorner_x_incidence C _ _)
  have hz : C.HZ (C.z p.val.1) q=1 := by
    exact (congrArg (C.HZ (C.z p.val.1)) p.property).symm.trans
      (qCorner_z_incidence C _ _)
  obtain ⟨a,ha,hunique⟩ := hpaths _ q _ hx hz
  have hp : PathMatch C (C.x p.val.1) q (C.z p.val.1) p.val := ⟨rfl,rfl,p.property⟩
  have ht : PathMatch C (C.x p.val.1) q (C.z p.val.1) t.val :=
    ⟨(congrArg Prod.fst heq).symm,(congrArg Prod.snd heq).symm,t.property⟩
  exact Subtype.ext ((hunique _ hp).trans (hunique _ ht).symm)

end FractionalDimension.Subdivision

namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision
variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- A supported X row has its group endpoint fixed by the old face and part. -/
theorem supported_x_group
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (x : Bool×G×U×V) (f : Face G I J)
    (h : xEntry a b invI invJ u v x f=1) :
    x.2.1=(if x.1 then a f.2.1*f.1*b f.2.2 else f.1) := by
  by_cases hb : x.1=true
  · simp only [xEntry,hb,ite_true,x11] at h
    split_ifs at h with hg
    · simpa [hb] using hg
    · norm_num at h
  · have hx : x.1=false := Bool.eq_false_iff.mpr hb
    simp only [xEntry,hx,Bool.false_eq_true,ite_false,x00] at h
    split_ifs at h with hg
    · simpa [hx] using hg
    · norm_num at h

omit [Fintype G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- A supported Z row retains the precise occurrence-labelled side endpoint. -/
theorem supported_z_group
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (r : R→I→F2) (z : ZLoc→J→F2) (y : Bool×G×R×ZLoc) (f : Face G I J)
    (h : zEntry a b invI invJ r z y f=1) :
    y.2.1=(if y.1 then f.1*b f.2.2 else a f.2.1*f.1) := by
  by_cases hb : y.1=true
  · simp only [zEntry,hb,ite_true,z01] at h
    split_ifs at h with hg
    · simpa [hb] using hg
    · norm_num at h
  · have hy : y.1=false := Bool.eq_false_iff.mpr hb
    simp only [zEntry,hy,Bool.false_eq_true,ite_false,z10] at h
    split_ifs at h with hg
    · simpa [hy] using hg
    · norm_num at h

noncomputable def occurrenceTags
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : Face G I J) :
    FaceOccurrence (exactSquares a b invI invJ u v r z hA hB) f →
      (Bool×U×V)×(Bool×R×ZLoc) := fun p =>
  let C := exactSquares a b invI invJ u v r z hA hB
  (( (C.x p.val.1).1,(C.x p.val.1).2.2),
   ( (C.z p.val.1).1,(C.z p.val.1).2.2))

theorem occurrenceTags_injective
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : Face G I J) :
    Function.Injective (occurrenceTags a b invI invJ u v r z hA hB f) := by
  let C := exactSquares a b invI invJ u v r z hA hB
  intro p t heq
  apply faceOccurrence_checkPair_injective C
    (exactSquares_unique_path a b invI invJ u v r z hA hB) f
  have hxp : xEntry a b invI invJ u v (C.x p.val.1) f=1 := by
    change C.HX (C.x p.val.1) f=1
    exact (congrArg (C.HX (C.x p.val.1)) p.property).symm.trans
      (qCorner_x_incidence C _ _)
  have hxt : xEntry a b invI invJ u v (C.x t.val.1) f=1 := by
    change C.HX (C.x t.val.1) f=1
    exact (congrArg (C.HX (C.x t.val.1)) t.property).symm.trans
      (qCorner_x_incidence C _ _)
  have hzp : zEntry a b invI invJ r z (C.z p.val.1) f=1 := by
    change C.HZ (C.z p.val.1) f=1
    exact (congrArg (C.HZ (C.z p.val.1)) p.property).symm.trans
      (qCorner_z_incidence C _ _)
  have hzt : zEntry a b invI invJ r z (C.z t.val.1) f=1 := by
    change C.HZ (C.z t.val.1) f=1
    exact (congrArg (C.HZ (C.z t.val.1)) t.property).symm.trans
      (qCorner_z_incidence C _ _)
  change (((C.x p.val.1).1,(C.x p.val.1).2.2),((C.z p.val.1).1,(C.z p.val.1).2.2))=
    (((C.x t.val.1).1,(C.x t.val.1).2.2),((C.z t.val.1).1,(C.z t.val.1).2.2)) at heq
  have hx := congrArg Prod.fst heq
  have hz := congrArg Prod.snd heq
  have hxb := congrArg Prod.fst hx
  have hzb := congrArg Prod.fst hz
  have hxg : (C.x p.val.1).2.1=(C.x t.val.1).2.1 := by
    rw [supported_x_group a b invI invJ u v _ f hxp,
      supported_x_group a b invI invJ u v _ f hxt,hxb]
  have hzg : (C.z p.val.1).2.1=(C.z t.val.1).2.1 := by
    rw [supported_z_group a b invI invJ r z _ f hzp,
      supported_z_group a b invI invJ r z _ f hzt,hzb]
  have hxl : (C.x p.val.1).2.2=(C.x t.val.1).2.2 := congrArg (fun w : Bool×U×V => w.2) hx
  have hzl : (C.z p.val.1).2.2=(C.z t.val.1).2.2 := congrArg (fun w : Bool×R×ZLoc => w.2) hz
  have hxfull : C.x p.val.1=C.x t.val.1 := Prod.ext hxb (Prod.ext hxg hxl)
  have hzfull : C.z p.val.1=C.z t.val.1 := Prod.ext hzb (Prod.ext hzg hzl)
  exact Prod.ext hxfull hzfull

variable [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- A uniform bound independent of the original group size and carrier scale. -/
theorem face_occurrence_card_le
    (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (f : Face G I J) :
    Fintype.card (FaceOccurrence (exactSquares a b invI invJ u v r z hA hB) f) ≤
      4*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc := by
  have hc := Fintype.card_le_of_injective (occurrenceTags a b invI invJ u v r z hA hB f)
    (occurrenceTags_injective a b invI invJ u v r z hA hB f)
  have heq : Fintype.card ((Bool×U×V)×(Bool×R×ZLoc))=
      4*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    ring
  exact hc.trans_eq heq

end FractionalDimension.TannerSubdivision