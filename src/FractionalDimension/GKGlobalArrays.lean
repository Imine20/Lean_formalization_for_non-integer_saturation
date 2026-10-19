import FractionalDimension.GKGlobalSpanning
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Actual occurrence arrays, pulled back from the genuine Z-corner partitions. -/
def global10 (a : I → G) (invI : I ≃ I) (c : G → I → J → F2) : Face G I J → F2 :=
  fun f => c (a f.2.1 * f.1) (invI f.2.1) f.2.2

def global01 (b : J → G) (invJ : J ≃ J) (c : G → I → J → F2) : Face G I J → F2 :=
  fun f => c (f.1 * b f.2.2) f.2.1 (invJ f.2.2)

@[simp] theorem global10_view (a : I → G) (invI : I ≃ I) (c : G → I → J → F2) (h : G) :
    view10 a invI (global10 a invI c) h = c h := by
  funext i j; simp [view10, global10, mul_assoc]

@[simp] theorem global01_view (b : J → G) (invJ : J ≃ J) (c : G → I → J → F2) (h : G) :
    view01 b invJ (global01 b invJ c) h = c h := by
  funext i j; simp [view01, global01, mul_assoc]

/-- The two reconstructions agree with the original physical word. -/
theorem global_reconstruct10 (a : I → G) (invI : I ≃ I) (w : Face G I J → F2)
    (c r : G → I → J → F2) (he : ∀ h, view10 a invI w h = c h + r h) :
    global10 a invI c + global10 a invI r = w := by
  funext f
  have hh := congrFun (congrFun (he (a f.2.1 * f.1)) (invI f.2.1)) f.2.2
  simpa [view10, global10, mul_assoc] using hh.symm

theorem global_reconstruct01 (b : J → G) (invJ : J ≃ J) (w : Face G I J → F2)
    (c r : G → I → J → F2) (he : ∀ h, view01 b invJ w h = c h + r h) :
    global01 b invJ c + global01 b invJ r = w := by
  funext f
  have hh := congrFun (congrFun (he (f.1 * b f.2.2)) f.2.1) (invJ f.2.2)
  simpa [view01, global01, mul_assoc] using hh.symm

/-- Cross-corner conservation, retaining every occurrence label. Here C0,R1
come from 10, and C1,R0 come from 01. -/
theorem global_conservation (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (w : Face G I J → F2) (c10 r10 c01 r01 : G → I → J → F2)
    (h10 : ∀ h, view10 a invI w h = c10 h + r10 h)
    (h01 : ∀ h, view01 b invJ w h = c01 h + r01 h) :
    global10 a invI c10 + global01 b invJ r01 =
      global01 b invJ c01 + global10 a invI r10 := by
  have hA := global_reconstruct10 a invI w c10 r10 h10
  have hB := global_reconstruct01 b invJ w c01 r01 h01
  have he := hA.trans hB.symm
  ext f
  have hh := congrFun he f
  change global10 a invI c10 f + global01 b invJ r01 f =
    global01 b invJ c01 f + global10 a invI r10 f
  simp only [Pi.add_apply] at hh
  linear_combination (norm := ring_nf) hh
  rw [show (2 : F2) = 0 by decide]
  simp

/-- A shared column keeps its CA coordinates; only the other occurrence and
its group endpoint change. No invariance under invI is used. -/
theorem global10_col11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (c : G → I → J → F2) (CA : Submodule F2 (I → F2))
    (hc : ∀ h, c h ∈ colSpace CA) (h : G) :
    view11 a b invI invJ (global10 a invI c) h ∈ colSpace CA := by
  intro j
  convert hc (h * (b (invJ.symm j))⁻¹) (invJ.symm j) using 1
  funext i
  simp [view11, global10, mul_assoc]

theorem global01_row11 (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (r : G → I → J → F2) (CB : Submodule F2 (J → F2))
    (hr : ∀ h, r h ∈ rowSpace CB) (h : G) :
    view11 a b invI invJ (global01 b invJ r) h ∈ rowSpace CB := by
  intro i
  convert hr ((a (invI.symm i))⁻¹ * h) (invI.symm i) using 1
  funext j
  simp [view11, global01, mul_assoc]

theorem global01_col00 (b : J → G) (invJ : J ≃ J)
    (c : G → I → J → F2) (CA : Submodule F2 (I → F2))
    (hc : ∀ h, c h ∈ colSpace CA) (h : G) :
    view00 (global01 b invJ c) h ∈ colSpace CA := by
  intro j; exact hc (h * b j) (invJ j)

theorem global10_row00 (a : I → G) (invI : I ≃ I)
    (r : G → I → J → F2) (CB : Submodule F2 (J → F2))
    (hr : ∀ h, r h ∈ rowSpace CB) (h : G) :
    view00 (global10 a invI r) h ∈ rowSpace CB := by
  intro i; exact hr (a i * h) (invI i)
end
end FractionalDimension.GKDistance
