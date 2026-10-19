import SmallBias.Certificate
open scoped BigOperators
namespace SmallBias
/-- Explicit regrouping of binary coordinates, preserving the actual addition. -/
def coordinates (s q : ℕ) : Bits (s*q) ≃+ (Fin s → Bits q) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i j; simp
  map_add' x y := rfl

lemma card_cloud (s q : ℕ) : Fintype.card (Fin s → Bits q) = 2^(s*q) := by
  rw [← Fintype.card_congr (coordinates s q).toEquiv, card_bits]

noncomputable def cloudCayley {s q N : ℕ} (a : Fin N → (Fin s → Bits q))
    (f : (Fin s → Bits q) → ℝ) (x : Fin s → Bits q) : ℝ :=
  (∑ i, f (x+a i)) / N

lemma cayley_coordinates {s q N : ℕ} (a : Fin N → Bits (s*q))
    (f : (Fin s → Bits q) → ℝ) (x : Bits (s*q)) :
    cloudCayley (fun i => coordinates s q (a i)) f (coordinates s q x) =
      cayley a (fun x => f (coordinates s q x)) x := by
  unfold cloudCayley cayley
  simp only [map_add]

lemma transport_spectral {s q N : ℕ} (a : Fin N → Bits (s*q)) (hN : 0<N)
    (ha : Certificate a) (f : (Fin s → Bits q) → ℝ) (hf : ∑ x, f x=0) :
    ∑ x, (cloudCayley (fun i => coordinates s q (a i)) f x)^2 ≤
      (8*(s*q+1)/(N:ℝ))*∑ x, (f x)^2 := by
  have hs := (coordinates s q).toEquiv.sum_comp f
  have hh : ∑ x, f (coordinates s q x) = 0 := hs.trans hf
  have h := certificate_spectral a hN ha (fun x => f (coordinates s q x)) hh
  simp_rw [← cayley_coordinates] at h
  have hsum (g : (Fin s → Bits q) → ℝ) :
      (∑ x : Bits (s*q), g (coordinates s q x)) = ∑ x, g x :=
    (coordinates s q).toEquiv.sum_comp g
  rw [hsum (fun x => (cloudCayley (fun i => coordinates s q (a i)) f x)^2),
    hsum (fun x => (f x)^2)] at h
  simpa only [Nat.cast_mul] using h

/-- Genuine auxiliary labels on the cloud group, with no assumed spectral data. -/
theorem exists_cloud_auxiliary (s q N : ℕ) (hN : 0<N) :
    ∃ a : Fin N → (Fin s → Bits q),
      (∀ i x, (x+a i)+a (id i)=x) ∧
      ∀ f : (Fin s → Bits q) → ℝ, (∑ x, f x)=0 →
        ∑ x, (cloudCayley a f x)^2 ≤ (8*(s*q+1)/(N:ℝ))*∑ x, (f x)^2 := by
  obtain ⟨a,ha⟩ := exists_certificate (s*q) N hN
  refine ⟨fun i => coordinates s q (a i), ?_, fun f hf => transport_spectral a hN ha f hf⟩
  intro i x
  have h := congrArg (coordinates s q) (occurrence_inverse a i ((coordinates s q).symm x))
  simpa only [map_add, AddEquiv.apply_symm_apply] using h

theorem exists_power_two_cloud (s q k : ℕ) :
    ∃ a : Fin (2^k) → (Fin s → Bits q),
      (∀ i x, (x+a i)+a (id i)=x) ∧
      ∀ f : (Fin s → Bits q) → ℝ, (∑ x, f x)=0 →
        ∑ x, (cloudCayley a f x)^2 ≤ (8*(s*q+1)/(2^k:ℕ))*∑ x, (f x)^2 :=
  exists_cloud_auxiliary s q (2^k) (by positivity)
end SmallBias
