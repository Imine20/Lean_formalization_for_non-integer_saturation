import GraphInterpolation.ConcreteLastKernelIdentificationV1

/-!
# All-level Poincare gap for the ORIGINAL full matrix tower and five occurrences

SOURCE_NOT_COMPILED. The actual geometric/analytic last-kernel proof supplies the
high central-even raw gap. Exactly 2*5 occurrences convert raw mass to probability
norm and normalized energy: the constant becomes kappa/10. Existing actual
orthogonal old/new descent, the original central-odd2/5 estimate and PROVED finite
prefix estimates then give ONE positive constant before ALL levels and functions.
There is no external spectral, finite-prefix, kernel-average or construction
certificate in these final theorem types. This source does not instantiate the
remaining same-family physical ConstructionInputs or prove the whole manuscript.
-/
namespace GraphInterpolation.ConcreteUniformFiveGapV1
open ConductorTower20261016 FractionalDimension.ConductorRestriction
open ConductorTower20261016.CentralParity20261016
open KernelAveraging20261016.ActualTowerProjection
open GraphInterpolation.ConcreteLastKernelIdentificationV1
open scoped MatrixGroups BigOperators
noncomputable section

/-- Exact raw-to-probability normalization, retaining the fifth central occurrence. -/
theorem raw_gap_iff_normalized_five (n : ℕ) (kappa : ℝ) (f : G n → ℝ) :
    kappa * (∑ x : G n, (f x) ^ 2) ≤ rawEnergy (reducedList n) f ↔
      (kappa / 10) * normSq f ≤ energy (reducedList n) f := by
  let N : ℝ := Fintype.card (G n)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (G n) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := G n))
  have hden : 0 < 10 * N := mul_pos (by norm_num) hN
  have he : energy (reducedList n) f = rawEnergy (reducedList n) f / (10 * N) := by
    change rawEnergy (reducedList n) f / (2 * N * (reducedList n).length) = _
    rw [reducedList_length]
    congr 1
    ring
  rw [he]
  change kappa * (∑ x : G n, (f x) ^ 2) ≤ rawEnergy (reducedList n) f ↔
    (kappa / 10) * ((∑ x : G n, (f x) ^ 2) / N) ≤ rawEnergy (reducedList n) f / (10 * N)
  have ha : ((kappa / 10) * ((∑ x : G n, (f x) ^ 2) / N)) * (10 * N) =
      kappa * (∑ x : G n, (f x) ^ 2) := by
    rw [div_mul_div_comm, div_mul_cancel₀ _ (ne_of_gt hden)]
  constructor
  · intro h
    exact (le_div_iff₀ hden).mpr (by simpa only [ha] using h)
  · intro h
    have hh := (le_div_iff₀ hden).mp h
    simpa only [ha] using hh

/-- All constants and the actual finite prefix precede every level and function. -/
theorem exists_original_uniform_five_poincare_explicit :
    ∃ (M : ℕ) (kappa p : ℝ), 0 < kappa ∧ 0 < p ∧
      (∀ n, n ≤ M → PoincareAt n p) ∧
      0 < min p (min (kappa / 10) (2 / 5 : ℝ)) ∧
      ∀ n, PoincareAt n (min p (min (kappa / 10) (2 / 5 : ℝ))) := by
  obtain ⟨M, _hM, kappa, hkappa, htail⟩ := exists_uniform_high_even_lastOld_graph_gap
  have hg : 0 < kappa / 10 := div_pos hkappa (by norm_num)
  have heven : ∀ n, M ≤ n → ∀ f : G (n + 1) → ℝ, (∀ x, f (-x) = f x) →
      (∑ x, f x) = 0 → lastOld n f = 0 →
      (kappa / 10) * normSq f ≤ energy (reducedList (n + 1)) f := by
    intro n hn f hf _hmean hzero
    exact (raw_gap_iff_normalized_five (n + 1) kappa f).mp
      (htail n (by omega) f hf hzero)
  obtain ⟨p, hp, hprefix, hpositive, hall⟩ :=
    uniform_poincare_of_even_last_new_tail_explicit M (kappa / 10) hg heven
  exact ⟨M, kappa, p, hkappa, hp, hprefix, hpositive, hall⟩

/-- Original full SL2(ZMod(3^n)), ALL n including0, ALL mean-zero real data. -/
theorem exists_original_uniform_five_poincare_gap :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ (2 / 5 : ℝ) ∧
      ∀ (n : ℕ) (f : G n → ℝ), (∑ x, f x) = 0 →
        delta * normSq f ≤ energy (reducedList n) f := by
  obtain ⟨M, kappa, p, _hkappa, _hp, _hprefix, hpositive, hall⟩ :=
    exists_original_uniform_five_poincare_explicit
  exact ⟨min p (min (kappa / 10) (2 / 5 : ℝ)), hpositive,
    (min_le_right p _).trans (min_le_right (kappa / 10) _), hall⟩

end
end GraphInterpolation.ConcreteUniformFiveGapV1
