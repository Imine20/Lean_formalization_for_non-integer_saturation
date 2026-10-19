import FractionalDimension.SubdivisionZDistance
import LLWHCloud_DistanceUpper

/-! Ordinary Pauli distance lower transfer on the unchanged physical code. -/
namespace FractionalDimension.Subdivision
open SquareGridCleaning DistanceUpper
open scoped Classical
variable {X Q Z F : Type*}
section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Z] [Fintype F] in
theorem original_matrices_orthogonal (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0) :
    (Matrix.of C.HX) * (Matrix.of C.HZ).transpose = 0 := by
  ext x z
  exact horth x z

/-- An ordinary seed distance lower bound gives a uniform linear-in-L lower
bound for every ordinary physical logical, including mixed X/Z Paulis. -/
theorem ordinary_distance_transfer (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconnX : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hconnZ : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcoverX : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (hcoverZ : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f,C.q0 f) ∨ e.val = (C.z f,C.q1 f))
    (B : ℕ) (hBX : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hBZ : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (hdegreeX : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (hdegreeZ : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (d : ℕ) (hseed : (FiniteCSS.code C.HX C.HZ (original_matrices_orthogonal C horth)).DistanceAtLeast d)
    (L : ℕ) (hodd : L % 2 = 1)
    (p : Pauli (Fintype.card (QSite C L)))
    (hp : (codeOfUniquePaths C horth hpaths L hodd).Logical p) :
    L*d ≤ coneControl B * pauliWeight p := by
  have hseedX : ∀ u : Q → F2, (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) →
      u ∉ matrixRowSpan C.HX → d ≤ weight u := by
    intro u hu hn
    have h := hseed (finWord u,0)
      ((logical_finWord_X_iff C.HX C.HZ (original_matrices_orthogonal C horth) u).mpr ⟨hu,hn⟩)
    rw [(pure_weights u).1] at h
    exact h
  have hseedZ : ∀ u : Q → F2, (∀ x : X, (∑ q : Q, C.HX x q * u q) = 0) →
      u ∉ matrixRowSpan C.HZ → d ≤ weight u := by
    intro u hu hn
    have h := hseed (0,finWord u)
      ((logical_finWord_Z_iff C.HX C.HZ (original_matrices_orthogonal C horth) u).mpr ⟨hu,hn⟩)
    rw [(pure_weights u).2] at h
    exact h
  let hphys := physical_matrices_commute_of_unique_paths C horth hpaths L hodd
  rcases CSSDistance.logical_pure_component
      (FiniteCSS.onFin (HXsub C L)) (FiniteCSS.onFin (HZsub C L))
      (FiniteCSS.onFin_orthogonal _ _ hphys) p hp with hx | hz
  · let w : QSite C L → F2 := fun q => p.1 (Fintype.equivFin (QSite C L) q)
    have he : finWord w = p.1 := by funext i; simp [finWord,w]
    rw [← he] at hx
    have hw := (logical_finWord_X_iff (HXsub C L) (HZsub C L) hphys w).mp hx
    have h := X_distance_transfer C horth hpaths hconnX hcoverX B hBX d hseedX hdegreeZ
      L hodd w hw.1 hw.2
    have hwt : weight w ≤ pauliWeight p := by
      calc
        _ = pauliWeight (finWord w,0) := (pure_weights w).1.symm
        _ = pauliWeight (p.1,0) := by rw [he]
        _ ≤ _ := CSSDistance.pureX_weight_le p
    exact h.trans (Nat.mul_le_mul_left (coneControl B) hwt)
  · let w : QSite C L → F2 := fun q => p.2 (Fintype.equivFin (QSite C L) q)
    have he : finWord w = p.2 := by funext i; simp [finWord,w]
    rw [← he] at hz
    have hw := (logical_finWord_Z_iff (HXsub C L) (HZsub C L) hphys w).mp hz
    have h := Z_distance_transfer C horth hpaths hconnZ hcoverZ B hBZ d hseedZ hdegreeX
      L hodd w hw.1 hw.2
    have hwt : weight w ≤ pauliWeight p := by
      calc
        _ = pauliWeight (0,finWord w) := (pure_weights w).2.symm
        _ = pauliWeight (0,p.2) := by rw [he]
        _ ≤ _ := CSSDistance.pureZ_weight_le p
    exact h.trans (Nat.mul_le_mul_left (coneControl B) hwt)

/-- Standard ordinary-distance predicate, with an explicit scale-independent constant. -/
theorem ordinary_distanceAtLeast (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconnX : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hconnZ : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcoverX : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (hcoverZ : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f,C.q0 f) ∨ e.val = (C.z f,C.q1 f))
    (B : ℕ) (hBX : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (hBZ : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (hdegreeX : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (hdegreeZ : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (d : ℕ) (hseed : (FiniteCSS.code C.HX C.HZ (original_matrices_orthogonal C horth)).DistanceAtLeast d)
    (L : ℕ) (hodd : L % 2 = 1) :
    (codeOfUniquePaths C horth hpaths L hodd).DistanceAtLeast ((L*d)/coneControl B) := by
  intro p hp
  have h := ordinary_distance_transfer C horth hpaths hconnX hconnZ hcoverX hcoverZ
    B hBX hBZ hdegreeX hdegreeZ d hseed L hodd p hp
  have hK : 0 < coneControl B := by unfold coneControl; omega
  calc
    _ ≤ (coneControl B * pauliWeight p) / coneControl B := Nat.div_le_div_right h
    _ = _ := Nat.mul_div_right _ hK

end Finite
end FractionalDimension.Subdivision
