import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A kernel-checked integral transversal of SL2(F3)

All twenty-four matrices have integer determinant one. Their reductions cover
EVERY actual determinant-one2x2matrix over ZMod 3. The finite proofs use kernel
`decide`, never native_decide; the Python enumeration only proposes the table.
-/
namespace FractionalDimension.SL2Mod3Transversal

abbrev IntegralSL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev Mod3SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

instance mod3SL2DecidableEq : DecidableEq Mod3SL2 :=
  inferInstanceAs (DecidableEq {A : Matrix (Fin 2) (Fin 2) (ZMod 3) // A.det = 1})

def mod3 : IntegralSL2 →* Mod3SL2 :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

def entries : Fin 24 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; -1, 0],
    !![0, 1; -1, -2],
    !![0, 1; -1, -1],
    !![0, -1; 1, 0],
    !![0, -1; 1, -2],
    !![0, -1; 1, -1],
    !![1, 0; 0, 1],
    !![1, 0; -2, 1],
    !![1, 0; -1, 1],
    !![1, -2; 0, 1],
    !![-2, 1; 1, -1],
    !![-2, 1; -1, 0],
    !![1, -1; 0, 1],
    !![-2, -1; 1, 0],
    !![-2, -1; -1, -1],
    !![-1, 0; 0, -1],
    !![-1, 0; -2, -1],
    !![-1, 0; -1, -1],
    !![-1, -2; 0, -1],
    !![-1, -2; 1, 1],
    !![-1, 1; -1, 0],
    !![-1, -1; 0, -1],
    !![-1, -1; 1, 0],
    !![-1, -1; -1, -2]]

theorem entries_det : ∀ i : Fin 24, (entries i).det = 1 := by decide

def candidate (i : Fin 24) : IntegralSL2 := ⟨entries i, entries_det i⟩

theorem candidates_cover : ∀ q : Mod3SL2, ∃ i : Fin 24, mod3 (candidate i) = q := by
  decide

theorem mod3_surjective : Function.Surjective mod3 := by
  intro q
  obtain ⟨i,hi⟩ := candidates_cover q
  exact ⟨candidate i,hi⟩

theorem card_Mod3SL2 : Fintype.card Mod3SL2 = 24 := by decide

noncomputable def transversal (q : Mod3SL2) : IntegralSL2 :=
  Classical.choose (mod3_surjective q)

@[simp] theorem transversal_reduces (q : Mod3SL2) : mod3 (transversal q) = q :=
  Classical.choose_spec (mod3_surjective q)

end FractionalDimension.SL2Mod3Transversal

#print axioms FractionalDimension.SL2Mod3Transversal.entries_det
#print axioms FractionalDimension.SL2Mod3Transversal.candidates_cover
#print axioms FractionalDimension.SL2Mod3Transversal.card_Mod3SL2
#print axioms FractionalDimension.SL2Mod3Transversal.transversal_reduces
