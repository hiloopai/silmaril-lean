module

public import Silmaril.Proofs.SSA.StandardResetLoop.Renewal

/-! Composition in the framed test. Total prefixes cannot sustain progress. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] {c d : I.T X} {f g : X → I.T Y}
  {P : Set W} {w : W} {s t u v z : Finset ℕ}

theorem diverges (s : Supports (↑s : Set ℕ) c) (p : Productive c w) : I.M.Diverges c w := by
  refine ⟨fun t v => (∃ D : Finset ℕ, Supports (↑D : Set ℕ) t) ∧ Productive t v,⟨⟨_,s⟩,p⟩,?_⟩
  rintro t v ⟨⟨D,s⟩,p⟩
  rcases Tree.cases t with rfl|⟨x,rfl⟩|⟨a,k,rfl⟩
  · exact (Bool.false_ne_true (scan_bot (renew p)).1).elim
  · exact (not_ret x p).elim
  obtain ⟨B,y,u,O,e,h,b,d,r⟩ := (productive_node.mp p).2 (D ∪ supp v)
  obtain ⟨d,f⟩ := Finset.disjoint_union_right.mp d
  have st : I.M.Step (Tree.node a k) v B (k y) u := ⟨a,k,O,y,rfl,e,h,b,⟨D,s,d⟩,f,rfl⟩
  exact .inr ⟨_,_,_,st,st.fs s,r⟩

theorem raw_eq (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) d)
    (e : ∀ o, I.M.ExitsTo c w o ↔ I.M.ExitsTo d w o) {i Q D} (p : Stable D Q) :
    May false c w i Q ↔ May false d w i Q :=
  ⟨transfer hc p (fun o => (e o).mp),transfer hd p (fun o => (e o).mpr)⟩

theorem quiet_eq (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) d)
    (p : Quiet c w) (q : Quiet d w) (nf : ¬ I.M.Faults c w)
    (e : I.M.out c w = I.M.out d w) : Matches c d w :=
  ⟨iff_of_false p.1 q.1,fun i _ _ h => (p.2 i _ _ h).trans
    ((raw_eq hc hd ((Machine.out_eq_iff'.mp e).2 nf).1 h).trans (q.2 i _ _ h).symm)⟩

theorem same_refl (c : I.T X) (P) : Same c c P := fun _ _ _ _ _ => ⟨.rfl,fun _ _ _ _ => .rfl⟩

theorem same_symm (h : Same c d P) : Same d c P := fun a p g w j =>
  ⟨(h a p g w j).1.symm,fun i D Q f => ((h a p g w j).2 i D Q f).symm⟩

theorem matches_trans {e : I.T X} (h : Matches c d w) (k : Matches d e w) : Matches c e w :=
  ⟨h.1.trans k.1,fun i D Q f => (h.2 i D Q f).trans (k.2 i D Q f)⟩

theorem same_trans {e : I.T X} (h : Same c d P) (k : Same d e P) : Same c e P :=
  fun a p g w j => matches_trans (h a p g w j) (k a p g w j)

theorem prefix_at (h : Matches c d w) (hf : FunSupports (↑u : Set ℕ) f) :
    Matches (c.bind f) (d.bind f) w := by
  constructor
  · rw [productive_bind,productive_bind,h.1,h.2 false _ _ (stable_live hf)]
  · intro i D Q hp
    rw [may_bind,may_bind]
    exact h.2 i _ _ (stable_may hf hp)

theorem _root_.SSA.StandardResetLoop.Same.prefix (h : Same c d P)
    (hf : FunSupports (↑u : Set ℕ) f) : Same (c.bind f) (d.bind f) P :=
  fun a p g w j => prefix_at (h a p g w j) hf

theorem retest_iff {J a b} (ht : I.M.Triple c P J) (hc : Supports (↑s : Set ℕ) c)
    (hs : Supports (↑t : Set ℕ) J) (ha : a ∈ P) (hj : Join a b w) {i z Q R}
    (p : Stable u Q) (q : Stable v R)
    (e : ∀ j x u v, (x,u) ∈ J → Join u b v → (Q j x v ↔ R j x v)) :
    May z c w i Q ↔ May z c w i R :=
  ⟨fun h => retest ht hc hs ha hj h q fun j x u v a k => (e j x u v a k).mp,
    fun h => retest ht hc hs ha hj h p fun j x u v a k => (e j x u v a k).mpr⟩

theorem suffix {J} (ht : I.M.Triple c P J) (hc : Supports (↑s : Set ℕ) c)
    (hs : Supports (↑t : Set ℕ) J) (hf : FunSupports (↑u : Set ℕ) f)
    (hg : FunSupports (↑v : Set ℕ) g) (e : ∀ x, Same (f x) (g x) {w | (x,w) ∈ J}) :
    Same (c.bind f) (c.bind g) P := by
  intro a ha b w j
  constructor
  · rw [productive_bind,productive_bind]
    exact or_congr_right (retest_iff ht hc hs ha j (stable_live hf) (stable_live hg)
      (fun _ x p v hp k => (e x p hp b v k).1))
  · intro i D Q h
    rw [may_bind,may_bind]
    exact retest_iff ht hc hs ha j (stable_may hf h) (stable_may hg h)
      fun i x p v hp k => (e x p hp b v k).2 i D Q h

theorem agree_bind {J} (hc : Supports (↑s : Set ℕ) c) (hf : FunSupports (↑u : Set ℕ) f)
    (hg : FunSupports (↑v : Set ℕ) g) (hs : Supports (↑z : Set ℕ) J) (ht : I.M.Triple c P J)
    (h : Same c d P) (e : ∀ x, Same (f x) (g x) {w | (x,w) ∈ J}) :
    Same (c.bind f) (d.bind g) P :=
  same_trans (suffix ht hc hs hf hg e) (h.prefix hg)

theorem _root_.SSA.StandardResetLoop.Good.bind {J}
    (hc : Supports (↑s : Set ℕ) c) (hf : FunSupports (↑t : Set ℕ) f)
    (hs : Supports (↑u : Set ℕ) J) (ht : I.M.Triple c P J) (pc : Good c P)
    (pf : ∀ x, Good (f x) {w | (x,w) ∈ J}) : Good (c.bind f) P := by
  intro a ha b w j
  obtain ⟨n,k⟩ := pc a ha b w j
  constructor
  · intro h
    obtain m := (productive_bind.mp h).resolve_left n
    obtain ⟨_,x,v,_,h,d,p,_⟩ := select m hc (supp b ∪ u)
    obtain ⟨r,j,h⟩ := ht.exits hs ha j h d
    exact (pf x r h b v j).1 p
  · intro i D Q p
    rw [may_bind,may_bind,k i _ _ (stable_may hf p)]
    exact retest_iff ht hc hs ha j (stable_may hf p) (stable_may hf p)
      fun i x r v h k => (pf x r h b v k).2 i D Q p

end SSA.StandardResetLoop.Proofs
