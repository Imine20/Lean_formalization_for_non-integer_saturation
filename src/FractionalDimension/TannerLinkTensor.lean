import FractionalDimension.LinkedSupportGeneralPairing

namespace FractionalDimension.TannerLink
open SupportMinimal LinkedSupport LinkedSupportGeneralPairing

/-- Reindex both weights and dual coordinates together; the codes stay in their
original coordinates. No permutation invariance of a code is used. -/
theorem minimal_weight_constant_reindex {n : ℕ} {R : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : IsMinimal C u)
    (r : R → Word n) (hspan : Submodule.span (ZMod 2) (Set.range r) = dual C)
    (e : Fin n ≃ Fin n) (w : Word n)
    (horth : ∀ k, ∑ i, (w i * u (e i)) * r k (e i) = 0)
    (a b : Fin n) (ha : u (e a) = 1) (hb : u (e b) = 1) : w a = w b := by
  have hh (k : R) : ∑ i, (w (e.symm i) * u i) * r k i = 0 := by
    rw [← e.sum_comp (fun i => (w (e.symm i) * u i) * r k i)]
    simpa only [Equiv.symm_apply_apply] using horth k
  simpa only [Equiv.symm_apply_apply] using
    minimal_weight_constant C u hu r hspan (fun i => w (e.symm i)) hh (e a) (e b) ha hb

/-- Row and column rigidity connects every supported tensor coordinate, for
any weight whose slice restrictions annihilate the actual dual spanning rows. -/
theorem tensor_weight_constant {n m : ℕ} {R S : Type*}
    (A : Submodule (ZMod 2) (Word n)) (B : Submodule (ZMod 2) (Word m))
    (u : Word n) (v : Word m) (hu : IsMinimal A u) (hv : IsMinimal B v)
    (r : R → Word n) (z : S → Word m)
    (hr : Submodule.span (ZMod 2) (Set.range r) = dual A)
    (hz : Submodule.span (ZMod 2) (Set.range z) = dual B)
    (eI : Fin n ≃ Fin n) (eJ : Fin m ≃ Fin m) (w : Fin n → Fin m → ZMod 2)
    (hc : ∀ i, u (eI i) = 1 → ∀ k, ∑ j, (w i j * v (eJ j)) * z k (eJ j) = 0)
    (hl : ∀ j, v (eJ j) = 1 → ∀ k, ∑ i, (w i j * u (eI i)) * r k (eI i) = 0)
    (i i' : Fin n) (j j' : Fin m)
    (hi : u (eI i) = 1) (hi' : u (eI i') = 1)
    (hj : v (eJ j) = 1) (hj' : v (eJ j') = 1) : w i j = w i' j' := by
  exact (minimal_weight_constant_reindex B v hv z hz eJ (w i) (hc i hi) j j' hj hj').trans
    (minimal_weight_constant_reindex A u hu r hr eI (fun k => w k j')
      (hl j' hj') i i' hi hi')

end FractionalDimension.TannerLink
