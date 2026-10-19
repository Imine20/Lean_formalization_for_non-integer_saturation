import FractionalDimension.AxisExtremal

namespace FractionalDimension.CarrierGeometry

/-- Pad with endpoint holds, preserving every original licensed step. -/
def CoordinateWord.pad {n : ℕ} (W : CoordinateWord n) (N : ℕ) (_hn : n ≤ N) :
    CoordinateWord N where
  cells := fun k => W.cells ⟨min k.val n, by omega⟩
  walls := fun k => if h : k.val < n then W.walls ⟨k.val, h⟩ else W.cells (Fin.last n)
  licensed := by
    intro k
    dsimp
    split_ifs with h
    · have he0 : (⟨min k.val n, by omega⟩ : Fin (n+1)) = (⟨k.val, h⟩ : Fin n).castSucc := by
        apply Fin.ext; dsimp; omega
      have he1 : (⟨min (k.val+1) n, by omega⟩ : Fin (n+1)) = (⟨k.val, h⟩ : Fin n).succ := by
        apply Fin.ext; dsimp; omega
      simpa only [he0, he1] using W.licensed ⟨k.val, h⟩
    · have he0 : (⟨min k.val n, by omega⟩ : Fin (n+1)) = Fin.last n := by
        apply Fin.ext; dsimp; omega
      have he1 : (⟨min (k.val+1) n, by omega⟩ : Fin (n+1)) = Fin.last n := by
        apply Fin.ext; dsimp; omega
      rw [he0, he1]
      unfold LicensedWall; omega

@[simp] theorem CoordinateWord.pad_start {n : ℕ} (W : CoordinateWord n) (N : ℕ) (hn : n ≤ N) :
    (W.pad N hn).cells 0 = W.cells 0 := by simp [CoordinateWord.pad]

@[simp] theorem CoordinateWord.pad_finish {n : ℕ} (W : CoordinateWord n) (N : ℕ) (hn : n ≤ N) :
    (W.pad N hn).cells (Fin.last N) = W.cells (Fin.last n) := by
  simp only [CoordinateWord.pad, Fin.val_last, min_eq_right hn]
  congr 1

theorem CoordinateWord.pad_license {n : ℕ} (W : CoordinateWord n) (N : ℕ) (hn : n ≤ N)
    (t : ℕ) (ht : ∃ k, W.walls k = t) : ∃ k, (W.pad N hn).walls k = t := by
  obtain ⟨k, hk⟩ := ht
  refine ⟨⟨k.val, by have := k.isLt; omega⟩, ?_⟩
  simpa [CoordinateWord.pad, k.isLt] using hk

/-- Arbitrary synchronized licensed coordinate words realize the actual
carrier graph. Each differing digit is set at its first available license. -/
theorem coordinateWords_realize {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) {n : ℕ}
    (X Y : CoordinateWord n) (g target : H)
    (hx : ∀ k, X.cells k < js.prod) (hy : ∀ k, Y.cells k < js.prod)
    (hd : ∀ i, encode g i ≠ encode target i →
      ∃ k, GateAt js i (X.walls k) ∨ GateAt js i (Y.walls k)) :
    ∃ p : (cellGraph js encode).Walk
      ⟨g, ⟨X.cells 0, hx 0⟩, ⟨Y.cells 0, hy 0⟩⟩
      ⟨target, ⟨X.cells (Fin.last n), hx _⟩, ⟨Y.cells (Fin.last n), hy _⟩⟩,
      p.length ≤ n := by
  classical
  let available (k : Fin n) (i : Fin js.length) :=
    GateAt js i (X.walls k) ∨ GateAt js i (Y.walls k)
  let setBefore (k : Fin (n+1)) (i : Fin js.length) :=
    ∃ j : Fin n, j.val < k.val ∧ available j i
  let sheet (k : Fin (n+1)) : H :=
    encode.symm (fun i => if setBefore k i then encode target i else encode g i)
  have hsheet (k : Fin (n+1)) (i : Fin js.length) :
      encode (sheet k) i = if setBefore k i then encode target i else encode g i := by
    simp [sheet]
  have hstart : sheet 0 = g := by
    apply encode.injective; funext i
    rw [hsheet]; simp [setBefore]
  have hfinish : sheet (Fin.last n) = target := by
    apply encode.injective; funext i
    rw [hsheet]
    split_ifs with h
    · rfl
    · by_contra hne
      obtain ⟨k, hk⟩ := hd i hne
      exact h ⟨k, k.isLt, hk⟩
  let T : LicensedTrace encode n := {
    cells := fun k => ⟨sheet k, ⟨X.cells k, hx k⟩, ⟨Y.cells k, hy k⟩⟩
    wallX := X.walls
    wallY := Y.walls
    licensedX := X.licensed
    licensedY := Y.licensed
    changes := by
      intro k i hi
      change encode (sheet k.castSucc) i ≠ encode (sheet k.succ) i at hi
      by_contra hn
      have he : setBefore k.castSucc i ↔ setBefore k.succ i := by
        constructor
        · rintro ⟨j, hj, hg⟩; exact ⟨j, by dsimp at *; omega, hg⟩
        · rintro ⟨j, hj, hg⟩
          have hjne : j ≠ k := by intro he; subst j; exact hn hg
          have hv : j.val ≠ k.val := fun he => hjne (Fin.ext he)
          exact ⟨j, by dsimp at *; omega, hg⟩
      apply hi
      simp only [hsheet, he]
  }
  obtain ⟨p, hp⟩ := T.exists_walk
  have he0 : T.cells 0 = (⟨g, ⟨X.cells 0, hx 0⟩, ⟨Y.cells 0, hy 0⟩⟩ : Cell H js.prod) := by
    simp [T, hstart]
  have he1 : T.cells (Fin.last n) =
      (⟨target, ⟨X.cells (Fin.last n), hx _⟩, ⟨Y.cells (Fin.last n), hy _⟩⟩ : Cell H js.prod) := by
    simp [T, hfinish]
  exact ⟨p.copy he0 he1, by simpa using hp⟩


/-- Every actual graph walk supplies synchronized licensed words. -/
theorem exists_licensedTrace_of_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) :
    ∃ T : LicensedTrace encode p.length, T.cells 0 = c ∧ T.cells (Fin.last p.length) = d := by
  classical
  have hw (k : Fin p.length) :=
    (adjacent_iff_licensed_walls encode _ _).mp (p.adj_getVert_succ k.isLt)
  choose X Y hx hy hd using fun k => (hw k).2
  let T : LicensedTrace encode p.length := {
    cells := fun k => p.getVert k.val
    wallX := X
    wallY := Y
    licensedX := hx
    licensedY := hy
    changes := hd
  }
  exact ⟨T, by simp [T], by simp [T]⟩

/-- A differing endpoint digit has a genuine licensed change somewhere on
the trace. This extracts licenses from actual paths without assuming any
normal form or optimizer. -/
theorem LicensedTrace.differing_digit_license {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {n : ℕ} (T : LicensedTrace encode n)
    (i : Fin js.length)
    (hi : encode (T.cells 0).sheet i ≠ encode (T.cells (Fin.last n)).sheet i) :
    ∃ k, GateAt js i (T.wallX k) ∨ GateAt js i (T.wallY k) := by
  classical
  by_contra hn
  have hnone : ∀ k, ¬(GateAt js i (T.wallX k) ∨ GateAt js i (T.wallY k)) := by
    simpa only [not_exists] using hn
  have constant : ∀ k, encode (T.cells k).sheet i = encode (T.cells 0).sheet i := by
    apply Fin.induction
    · rfl
    · intro k ih
      have he : encode (T.cells k.castSucc).sheet i = encode (T.cells k.succ).sheet i := by
        by_contra hne
        exact hnone k (T.changes k i hne)
      exact he.symm.trans ih
  exact hi (constant _).symm

end FractionalDimension.CarrierGeometry

