import FractionalDimension.CliqueBlowupSpheres
import FractionalDimension.CliqueBlowup
import Mathlib.Logic.Equiv.Sum

/-!
Exact transfer from a projection-defined physical clique graph to the sigma
of its actual fibers. No distance certificate or quasi-isometry is assumed.
-/

namespace FractionalDimension.ProjectionBlowupSpheres
open scoped BigOperators
open CliqueBlowupSpheres MetricTransport
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*}

def fiberEquiv (π : V → C) : V ≃ Σ c, {v // π v = c} :=
  (Equiv.sigmaFiberEquiv π).symm

theorem fiberEquiv_adj (G : SimpleGraph C) (π : V → C) (a b : V) :
    (cliqueBlowup G π).Adj a b ↔
      (blowupGraph G (fun c => {v // π v = c})).Adj (fiberEquiv π a) (fiberEquiv π b) := by
  change (a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b))) ↔
    (fiberEquiv π a ≠ fiberEquiv π b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
  simp only [ne_eq, (fiberEquiv π).injective.eq_iff]

theorem fiber_nonempty (π : V → C) (hπ : Function.Surjective π) (c : C) :
    Nonempty {v // π v = c} := by
  obtain ⟨v,hv⟩ := hπ c
  exact ⟨⟨v,hv⟩⟩

theorem fiberEquiv_dist (G : SimpleGraph C) (π : V → C)
    (hπ : Function.Surjective π) (hG : G.Connected) (a b : V) :
    (blowupGraph G (fun c => {v // π v = c})).dist
      (fiberEquiv π a) (fiberEquiv π b) = (cliqueBlowup G π).dist a b := by
  letI : ∀ c, Nonempty {v // π v = c} := fiber_nonempty π hπ
  exact dist_eq_of_equiv (fiberEquiv π) (fiberEquiv_adj G π)
    (cliqueBlowup_connected π hπ hG) (blowup_connected hG) a b

theorem sphere_card_equiv {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hdist : ∀ a b, H.dist (e a) (e b) = G.dist a b) (a : V) (r : ℕ) :
    (sphere G a r).card = (sphere H (e a) r).card := by
  classical
  apply Finset.card_bij (fun b _ => e b)
  · intro b hb
    rw [mem_sphere, hdist]
    exact (mem_sphere G a b r).mp hb
  · intro b _ c _ hbc
    exact e.injective hbc
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [mem_sphere]
    have hd := hdist a (e.symm b)
    rw [e.apply_symm_apply] at hd
    exact hd.symm.trans ((mem_sphere H (e a) b r).mp hb)

theorem actual_sphere_card_eq [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C)
    (hπ : Function.Surjective π) (hG : G.Connected) (a : V) (r : ℕ) :
    (sphere (cliqueBlowup G π) a r).card =
      (sphere (blowupGraph G (fun c => {v // π v = c})) (fiberEquiv π a) r).card :=
  sphere_card_equiv (fiberEquiv π) (fiberEquiv_dist G π hπ hG) a r

theorem actual_fiber_card [Fintype V] (π : V → C) (c : C) :
    Fintype.card {v // π v = c} =
      (Finset.univ.filter (fun v => π v = c)).card := by
  classical
  exact Fintype.card_subtype _

/-- Exact physical sphere counts at radii at least two retain every vertex
in every genuine projection fiber. -/
theorem sphere_card_eq_fiber_sum [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C)
    (hπ : Function.Surjective π) (hG : G.Connected)
    (a : V) (r : ℕ) (hr : 2 ≤ r) :
    (sphere (cliqueBlowup G π) a r).card =
      ∑ c ∈ sphere G (π a) r, (Finset.univ.filter (fun v => π v = c)).card := by
  letI : ∀ c, Nonempty {v // π v = c} := fiber_nonempty π hπ
  rw [actual_sphere_card_eq G π hπ hG]
  rw [sphere_card_eq_sum hG (fiberEquiv π a) r hr]
  simp only [fiberEquiv, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk, actual_fiber_card]

/-- Radius one includes the root fiber with the root itself removed. -/
theorem sphere_one_card_eq_fiber_sum [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C)
    (hπ : Function.Surjective π) (hG : G.Connected) (a : V) :
    (sphere (cliqueBlowup G π) a 1).card =
      (∑ c ∈ sphere G (π a) 1, (Finset.univ.filter (fun v => π v = c)).card) +
        ((Finset.univ.filter (fun v => π v = π a)).card - 1) := by
  rw [actual_sphere_card_eq G π hπ hG, sphere_one_card_eq]
  simp only [fiberEquiv, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk, actual_fiber_card]
  exact congrArg
    (fun n : ℕ => (∑ c ∈ sphere G (π a) 1,
      (Finset.univ.filter (fun v => π v = c)).card) + (n - 1))
    (actual_fiber_card π (π a))

/-- All integer radii, with the microscopic correction included explicitly. -/
theorem transfer_actual_sphere_power_bounds [Fintype V] [Fintype C]
    (G : SimpleGraph C) (π : V → C)
    (hπ : Function.Surjective π) (hG : G.Connected)
    (a : V) (r ν : ℕ) (hr : 1 ≤ r)
    (hν : ∀ c, (Finset.univ.filter (fun v => π v = c)).card ≤ ν)
    (p lower upper : ℝ)
    (hlower : lower * (r : ℝ)^p ≤ ((sphere G (π a) r).card : ℝ))
    (hupper : ((sphere G (π a) r).card : ℝ) ≤ upper * (r : ℝ)^p) :
    lower * (r : ℝ)^p ≤ ((sphere (cliqueBlowup G π) a r).card : ℝ) ∧
      ((sphere (cliqueBlowup G π) a r).card : ℝ) ≤
        (ν : ℝ)*(upper+1)*(r : ℝ)^p := by
  letI : ∀ c, Nonempty {v // π v = c} := fiber_nonempty π hπ
  rw [actual_sphere_card_eq G π hπ hG]
  exact transfer_sphere_power_bounds hG (fiberEquiv π a) r ν hr
    (fun c => (actual_fiber_card π c).trans_le (hν c)) p lower upper hlower hupper

end
end FractionalDimension.ProjectionBlowupSpheres
