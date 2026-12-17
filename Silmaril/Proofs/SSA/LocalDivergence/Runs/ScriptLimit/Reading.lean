module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Marks

/-!
# Carry a script reading beside the projected loop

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

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open PoolScripts
open _root_.SSA.Designated.Ref

variable {v : Site E X} {w : Query v Z} (a : Reply w d τ)
  {live : ℕ → Prop} {side : ℕ → Peers E} {s : World E}

omit [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
private theorem change_resume {d₀ : Z → (thr A).Tr (Y ⊕ Z)} {s t : Peers E}
    {B N : Finset A} {l : MvLbl A (Heap A) (thr A).Fml (Y ⊕ Z)} {b : Bool}
    (r : (E.resume (model A).Mt (thr A).sem (Tree.go d₀) fun _ => False).move s B N l b t)
    (no : ∀ a z p o, l ≠ .cont a (.inr z) p o) :
    (E.resume (model A).Mt (thr A).sem (Tree.go d) fun _ => False).move s B N l b t := by
  rcases r with ⟨h, flag⟩ | outside
  · refine .inl ⟨?_, flag⟩
    cases h with
    | thr rel step => exact .thr rel step
    | @resume _ _ _ _ _ x _ _ free empty parts =>
      cases x with
      | inl y => exact .resume free empty parts
      | inr z => exact (no _ _ _ _ rfl).elim
  exact .inr outside

private theorem named (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d) :
    (E.resume (model A).Mt (thr A).sem (Tree.go d) fun _ => False).Named v.names :=
  e.known.env.resume Heap.w1
    (Model.mt_persAct (I := model A) localActD16 Heap.w1)
    (Model.mt_equivariant (I := model A) equivariantD16)
    (Model.mt_noInvent (I := model A) noInventD16 Heap.w1)
    (thr A).sem_smul hd.resume e.base (fun _ _ _ h => h)

theorem bridge (e : Entry sc J d τ v) (rep : v.represents s)
    (r : Reading w live side) :
    BRel (thr A).sem E (Tree.go d) ((a.cores 0).withEnv (a.perms 0 • side 0)) s := by
  obtain ⟨D, σ, q⟩ := s
  obtain ⟨sub, rfl, rfl⟩ := rep
  rw [a.initial, a.play.start, one_smul, r.initial]
  have b := split_brelD16 (d := Tree.go d) e.head e.fit w.frame sub
    (Cfg.ids_of_supportsD16 e.known.pool) (Tree.rounds d w.rounds (τ v.input))
  rwa [Tree.rounds_go, Cfg.setThr_self e.head] at b

theorem supported (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (r : Reading w live side) (i : ℕ) (pre : ∀ j < i, live j) :
    Supports (↑(w.word.seen v.names i) : Set A) (side i) := by
  induction i with
  | zero =>
    rw [r.initial]
    have id := (Cfg.supports_thr e.known.pool e.head).1
    have pool : Supports (↑v.names : Set A) (v.pool.sansD16 v.root) :=
      Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr e.known.pool id) id) Tbl.supports_nil
    exact supports_pair pool (supports_pair w.visible.initial e.known.state)
  | succ i ih =>
    exact ((named e hd).made _ _ _ _ _ _ _ (w.word.seen_mono v.names (Nat.zero_le i))
      (ih fun j h => pre j (Nat.lt_succ_of_lt h))
      (change_resume (r.next i (pre i (Nat.lt_succ_self _))) (r.noFeedback i (pre i (Nat.lt_succ_self _))))).1

omit [Nominal A X] in
theorem frame_at (r : Reading w live side) (i : ℕ) (pre : ∀ j < i, live j) :
    (a.perms i • side i).2.1 = a.perms i • w.word.frame i := by
  change a.perms i • (side i).2.1 = _
  cases i with
  | zero => rw [r.initial]
  | succ i => rw [r.frame i (pre i (Nat.lt_succ_self _))]

theorem read_line (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (r : Reading w live side) {i : ℕ} (pre : ∀ j < i, live j) (hi : live i)
    (br : BRel (thr A).sem E (Tree.go d) ((a.cores i).withEnv (a.perms i • side i)) s) :
    ∃ t, BRel (thr A).sem E (Tree.go d) ((a.cores (i+1)).withEnv (a.perms (i+1) • side (i+1))) t ∧
      (sys (model A).Mt (thr A).sem E).Reach s t ∧
      ((w.word.line i).outside = some true → ThroughMark (sys (model A).Mt (thr A).sem E) s t) := by
  let L := E.resume (model A).Mt (thr A).sem (Tree.go d) fun _ => False
  let b := (w.word.line i).outside.getD false
  have on := r.active i hi
  have sync := Supports.smul_eq_of_eqOn (supported e hd r i pre) (agrees (a.play.glue i on))
  have mv := (named e hd).move _ (a.play.allowed i on) _ _ _ _ _ _ (change_resume (r.next i hi) (r.noFeedback i hi))
  let l := (w.word.line i).rename (a.perms (i+1))
  change L.move (a.perms (i+1) • side i : Peers E) l.made l.learnt l.label b
    (a.perms (i+1) • side (i+1) : Peers E) at mv
  rw [← sync] at mv
  have pass := a.play.pass i on
  rw [← frame_at a r i pre, ← frame_at a r (i+1) (fun j hj => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact pre j h
    exact hi)] at pass
  obtain ⟨u, walk, move⟩ := (pass_iff L.part (fun q B N l y => L.move q B N l b y)
    (w.word.line i).outside).mpr ⟨_, _, _, mv, pass⟩
  change (sys (model A).Mt (thr A).sem L).SReach _ u at walk
  change (sys (model A).Mt (thr A).sem L).move u b _ at move
  rw [show sys (model A).Mt (thr A).sem L = _ from sys_resume E _ _] at walk move
  let sim := resume_merge (sem := (thr A).sem) (E := E) (d := Tree.go d) Heap.w1
    (Model.mt_persAct (I := model A) localActD16 Heap.w1)
  obtain ⟨u', path, bu⟩ := sim.reach br (Sys3.sreach_apart walk).reach
  rcases move with ⟨step, unmarked⟩ | outside
  · obtain ⟨t, more, bt⟩ := sim.reach bu (Sys.Reach.step (.inr step))
    exact ⟨t, bt, path.trans more, fun h => (unmarked (by simp [b, h])).elim⟩
  obtain ⟨b', t, event, keeps, bt⟩ := sim.move _ _ _ _ bu outside
  exact ⟨t, bt, path.trans (Sys.Reach.move event),
    fun h => ⟨u', t, path, keeps (by simp [b, h]) ▸ event, .refl _⟩⟩

theorem read_to (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (rep : v.represents s) (r : Reading w live side) (i : ℕ) (pre : ∀ j < i, live j) :
    ∃ t, BRel (thr A).sem E (Tree.go d) ((a.cores i).withEnv (a.perms i • side i)) t ∧
      (sys (model A).Mt (thr A).sem E).Reach s t ∧
      (∀ j < i, (w.word.line j).outside = some true → ThroughMark (sys (model A).Mt (thr A).sem E) s t) := by
  induction i with
  | zero => exact ⟨s, bridge a e rep r, .refl _, fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ i ih =>
    have prev := fun j hj => pre j (Nat.lt_succ_of_lt hj)
    obtain ⟨u, br, path, old⟩ := ih prev
    obtain ⟨t, bt, more, new⟩ := read_line a e hd r prev (pre i (Nat.lt_succ_self _)) br
    refine ⟨t, bt, path.trans more, fun j hj mark => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact append (old j h mark) more
    exact prepend path (new mark)

include a in
theorem read_forever (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (rep : v.represents s) (r : Reading w (fun _ => True) side) (marks : w.word.marked) :
    (sys (model A).Mt (thr A).sem E).Inf s := by
  let P := fun i t => BRel (thr A).sem E (Tree.go d) ((a.cores i).withEnv (a.perms i • side i)) t
  let due := fun i => (w.word.line i).outside = some true
  apply limit (P := P) (due := due) (i := 0) _ _ (bridge a e rep r)
  · intro i u h
    obtain ⟨t, bt, path, mark⟩ := read_line a e hd r (fun _ _ => trivial) trivial h
    refine .inr ⟨i+1, t, Nat.lt_succ_self _, bt, path, fun m hm hj h => ?_⟩
    have eq : m = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hm
    exact mark (eq ▸ h)
  intro i
  obtain ⟨j, ge, _, mark⟩ := marks i
  exact ⟨j, ge, mark⟩

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
