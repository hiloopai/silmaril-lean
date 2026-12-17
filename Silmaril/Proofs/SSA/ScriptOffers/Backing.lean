module

public import Silmaril.SSA.ScriptOffers.Batch.Thms

/-! Replay of the side of a projected source trace. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {n i : ℕ} {t : A} {x : X} {p : Owned A} {o : Option (thr A).Fml}
  (r : Batch v c n)

omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
private theorem converted {a b : Peers E} {B N : Finset A} {l} {mark : Bool}
    (m : (observer E c).move a B N l mark b)
    (no : ∀ t x p o, l ≠ .cont t (.inr x) p o) :
    (observer E d).move a B N (mapLabel (Sum.map id τ) l) mark b := by
  have conv {l₀ : MvLbl A (Heap A) (thr A).Fml Y} (h : LRel NoRes l l₀) :
      LRel NoRes (mapLabel (Sum.map id τ) l) l₀ := by
    cases h with
    | quiet => exact .quiet
    | node k => exact .node k
    | cont _ _ _ h => exact h.elim
  rcases m with ⟨act, unmarked⟩ | ⟨l₀, rel, env⟩
  · refine .inl ⟨?_, unmarked⟩
    cases act with
    | thr h act => exact .thr (conv h) act
    | @resume σ g g' q t z p o id out side =>
      cases z with
      | inr x => exact (no _ _ _ _ rfl).elim
      | inl y =>
        have eq : Tree.go c (.inl y) = Tree.go d (.inl y) := rfl
        rw [eq] at side ⊢
        exact .resume id out side
  exact .inr ⟨l₀, conv rel, env⟩

omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
private theorem unpack {a b : Peers E} {B N : Finset A} {mark : Bool}
    (m : (observer E c).move a B N (.cont t (.inr x) p o) mark b) :
    mark = false ∧ b.1 = (a.1.setThr t (Tree.dagger c x) p).putTok t o ∧ b.2.2 = a.2.2 ∧
      BigJoin (b.1.part (E.part b.2.2)) b.1.slots b.2.1 := by
  rcases m with ⟨act, off⟩ | ⟨_, h, _⟩
  · cases act with
    | thr h _ => exact h.not_cont.elim
    | resume _ _ side =>
      refine ⟨Bool.eq_false_iff.mpr off, ?_, rfl, side⟩
      rfl
  exact h.not_cont.elim


omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
/-- Exit collections, sibling steps and outside events replay in the
target resumption context. No comparison of the bodies is needed. -/
theorem Batch.next (h : ¬ r.feedback i) :
    let l := ((r.script τ).line i)
    (observer E d).move (r.side i) l.made l.learnt l.label (l.outside.getD false) (r.side (i+1)) := by
  exact converted (r.run.move i) fun t x p o eq => h ⟨t, x, p, o, eq⟩

omit [Nominal A X] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
/-- A collection reinstalls the source tree with the token. It
cannot itself discharge an outside mark. -/
theorem Batch.return_side (h : (r.word.line i).label = .cont t (.inr x) p o) :
    (r.word.line i).outside ≠ some true ∧
    (r.side (i+1)).1 = ((r.side i).1.setThr t (Tree.dagger c x) p).putTok t o ∧
    (r.side (i+1)).2.2 = (r.side i).2.2 ∧
    BigJoin ((r.side (i+1)).1.part (E.part (r.side (i+1)).2.2)) (r.side (i+1)).1.slots (r.side (i+1)).2.1 := by
  have m := r.run.move i
  dsimp only at m
  rw [h] at m
  obtain ⟨off, side⟩ := unpack m
  exact ⟨fun on => by simp [on] at off, side⟩

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- The entire projected script is an offer, including its infinite suffix. -/
theorem Batch.offered (vis : PoolScripts.Visible (r.script τ) v.names) :
    (r.query vis).offered c τ := by
  let target := v.single (Tree.bind (Tree.rounds c n v.input) (Tree.rmap τ))
  have start : PRel (Img τ) (ImgX τ) (r.xs 0).2 target.2 := by
    rw [r.first]
    exact ⟨rfl, rfl, MRel.single v.root ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  obtain ⟨ys, init, rel, mv⟩ := r.run.project start
  exact ⟨ys, Prod.ext ((rel 0).1.trans (congrArg Prod.fst r.first)) init, fun i _ => mv i⟩

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- The side of the source is a reading on all non-feedback letters. -/
theorem Batch.reading (vis : PoolScripts.Visible (r.script τ) v.names) {live : ℕ → Prop}
    (h : ∀ i, live i → ¬ r.feedback i) : Reading (r.query vis) live r.side := by
  refine ⟨r.initial, fun i _ => r.run.live i, fun i _ => (r.run.frame (i+1)).symm,
    fun i hi => Batch.next r (h i hi), ?_⟩
  intro i hi t z p o eq
  change mapLabel (Sum.map id τ) (r.word.line i).label = _ at eq
  cases k : (r.word.line i).label with
  | quiet => rw [k] at eq; cases eq
  | node _ => rw [k] at eq; cases eq
  | cont s val a b =>
    cases val with
    | inl y => rw [k] at eq; cases eq
    | inr x => exact h i hi ⟨s, x, a, b, k⟩

end SSA.Designated.SC.Std.ScriptOffers.Proofs
