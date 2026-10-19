import FractionalDimension.Covering

/-! Exact metric transport tools for graph maps and finite clique blowups. -/
namespace FractionalDimension.MetricTransport

/-- Mapping adjacent vertices to equal or adjacent vertices maps every actual
walk to an actual walk whose length does not increase. -/
theorem exists_walk_of_adj_or_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : V → W)
    (hf : ∀ {u v}, G.Adj u v → f u=f v ∨ H.Adj (f u) (f v))
    {u v : V} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | @cons u v w huv p ih =>
    obtain ⟨q,hq⟩ := ih
    rcases hf huv with heq | hadj
    · refine ⟨q.copy heq.symm rfl, ?_⟩
      simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, Nat.succ_eq_add_one] using hq.trans (Nat.le_succ _)
    · exact ⟨q.cons hadj, by simpa only [SimpleGraph.Walk.length_cons] using Nat.succ_le_succ hq⟩

/-- The graph distance really contracts; reachability is required in the
source because Mathlib assigns zero to distances between disconnected points. -/
theorem dist_le_of_adj_or_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : V → W)
    (hf : ∀ {u v}, G.Adj u v → f u=f v ∨ H.Adj (f u) (f v))
    {u v : V} (hreach : G.Reachable u v) : H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p,hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := exists_walk_of_adj_or_eq f hf p
  exact (H.dist_le q).trans (hq.trans_eq hp)

/-- A graph equivalence preserves actual path distances in connected graphs. -/
theorem dist_eq_of_equiv {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (hG : G.Connected) (hH : H.Connected) (u v : V) :
    H.dist (e u) (e v)=G.dist u v := by
  apply Nat.le_antisymm
  · exact dist_le_of_adj_or_eq e (fun h => Or.inr ((he _ _).mp h)) (hG u v)
  · have hf : ∀ {x y}, H.Adj x y →
        e.symm x=e.symm y ∨ G.Adj (e.symm x) (e.symm y) := by
      intro x y hxy
      exact Or.inr ((he _ _).mpr (by simpa using hxy))
    simpa using dist_le_of_adj_or_eq e.symm hf (hH (e u) (e v))

end FractionalDimension.MetricTransport