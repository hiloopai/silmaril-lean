module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Marks
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reading

/-!
# Reconstruct the loop and all live children at a projected return

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

namespace Proofs

open _root_.SSA.Std (localActD16)
open PoolScripts

variable {v : Site E X} {w : Query v Z} {a : Reply w d τ}
  {s : World E} {i : ℕ} {side : Peers E} {z : Z} {p : Owned A} {o : Option (thr A).Fml}

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem landing_head {σ} (l : a.landing i side z p o σ) :
    σ.pool.val v.root = some (Tree.dagger d z, p) := by
  obtain ⟨_, _, _, out, _, _, undo, cont, split⟩ := l
  obtain ⟨_, _, res, _, thread, _⟩ := undo.pend _ (FMap.mem_dom_of_eq_some out)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (res.symm.trans out))
  obtain ⟨_, bound, rfl⟩ := cont.thr thread
  rw [Tree.go_inr] at bound
  exact split.pool.left bound

omit [Infinite A] in
private theorem erased {U : Type} {l r : FMap A U} (t : A)
    (here : l.val t = r.val t) (away : l.erase t = r.erase t) : l.val = r.val := by
  funext i
  by_cases same : i = t
  · rwa [same]
  have h := congrArg (fun m : FMap A U => m.val i) away
  simpa only [FMap.val_erase_of_ne _ same] using h

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem landing_unique {σ σ'} (l : a.landing i side z p o σ) (r : a.landing i side z p o σ') :
    σ = σ' := by
  obtain ⟨b, u, y, out, tok, after, undo, cont, split⟩ := l
  obtain ⟨b', u', y', out', tok', after', undo', cont', split'⟩ := r
  have eq := after.trans after'.symm
  have before : b = b' :=
    Cfg.ext' (congrArg (·.toTbl) eq) (congrArg (·.pool.val) eq)
      (erased _ (tok.trans tok'.symm) (congrArg (·.tok) eq))
      (FMap.ext_val (erased _ (out.trans out'.symm) (congrArg (·.out) eq))) (congrArg (·.rest) eq)
  subst b'
  have hu := undo.func undo'
  subst u'
  have hy := cont.cont_func cont'
  subst y'
  exact split.func split'

omit [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
private theorem selected {u t : ScriptLimit.Core A (Y ⊕ Z)}
    (path : Steps (model A).Mt (thr A).sem side.2.1 u t) :
    (W3r (model A).Mt (thr A).sem E (Tree.go d)).joined.Reach (u.withEnv side) (t.withEnv side) := by
  induction path with
  | refl => exact .refl _
  | @tail b c _ step ih =>
    obtain ⟨_, _⟩ := b
    obtain ⟨_, _⟩ := c
    cases step with
    | mk fit act fresh => exact ih.trans (Sys.Reach.step (.inl (.mk fit act fresh)))

omit [Nominal A Y] [Nominal A Z] in
private theorem collected {b b' : Cfg A (model A).sig (Heap A) (thr A).Fml (Y ⊕ Z)}
    {g g' : Owned A} {l : MvLbl A (Heap A) (thr A).Fml (Y ⊕ Z)} {t : A}
    (h : Move (thr A).sem b g l b' g') (eq : l = .cont t (.inr z) p o) :
    b.out.val t = some (.inr z, p) ∧ b.tok.val t = o ∧ (b.dropOut t).dropTok t = b' := by
  cases h <;> cases eq
  exact ⟨by assumption, rfl, rfl⟩

theorem land (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (rep : v.represents s) (k : Cut a) :
    ∃ t, (sys (model A).Mt (thr A).sem E).Reach s t ∧
      (k.marked → ThroughMark (sys (model A).Mt (thr A).sem E) s t) ∧
      t.1 ⊆ (a.cores (k.pos+1)).1 ∧ t.2.2 = k.peers.2.2 ∧ Fits (thr A).sem t.2.1 (E.part t.2.2) ∧
      a.landing k.pos k.peers k.image k.part k.token t.2.1 := by
  obtain ⟨u, br, path, marks⟩ := read_to a e hd rep k.reading k.pos (fun _ h => h)
  obtain ⟨b, whole, stretch, _, move, _, _, names⟩ := a.play.pass k.pos k.live
  obtain ⟨out, tok, after⟩ := collected move k.result
  rw [← frame_at a k.reading k.pos (fun _ h => h)] at stretch
  let sim := resume_merge (sem := (thr A).sem) (E := E) (d := Tree.go d) Heap.w1
    (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
  obtain ⟨t, more, bt⟩ := sim.reach br (selected stretch)
  have sub : b.1 ⊆ (a.cores (k.pos+1)).1 := by
    rw [names]; exact Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨t, path.trans more, ?_, bt.names.trans sub, bt.q_eq, ?_⟩
  · rintro ⟨j, less, mark⟩
    exact append (marks j less mark) more
  obtain ⟨pending, picked, undo, bind, rel, _⟩ := bt
  have split := rel.split.1
  have fit : Fits (thr A).sem t.2.1 (E.part t.2.2) := by cases rel; assumption
  exact ⟨fit, b.2, pending, picked, out, tok, after, undo, bind, split⟩

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
