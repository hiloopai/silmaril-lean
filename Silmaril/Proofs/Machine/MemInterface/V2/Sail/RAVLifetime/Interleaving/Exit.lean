module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Joins

/-! Compose the reached cut, interleaving and cleanup without changing
any timestamp choices in the middle segment. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

open Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

variable {ps : List (Bool × Byte)} {m : Mem} {u : SailState V} {v : RAVState V}
    {tr : List (SailState V × RAVState V)}

theorem after_stores (ok : Ready pair tasks (fromSail m) fromRAV)
    (go : Execution Consume tasks ps spent) (path : Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v)) :
    Execution Reply v.2 cleanup (finalData v.2) ∧ (finalData v.2).mem = SSA.FMap.empty := by
  have a := resulting (i := false) ok go path current₁
  have b := resulting (i := true) ok go path ⟨_, current₂⟩
  have xs : [1, 2] = stream false ps :=
    (shuffle_iff.1 go false).trans (List.append_nil _)
  have bs : [3] = stream true ps :=
    (shuffle_iff.1 go true).trans (List.append_nil _)
  rw [← xs] at a
  rw [← bs] at b
  change Owns v.2 20 8 2 at a
  change Owns v.2 21 9 3 at b
  obtain ⟨x, y⟩ := join_two (by decide) (by decide) (by decide) a b
  let z := (v.2.join 0 20).join 0 21
  have read : Reply z (.read 0 first 2) z := by
    obtain ⟨g, h⟩ := x
    exact (read_iff (c := first) h).2 ⟨rfl, rfl⟩
  have free1 : Reply z (.free 0 second) (remove z 9) := delete y
  have free2 : Reply (remove z 9) (.free 0 first) (finalData v.2) :=
    delete (other_live x (show 8 ≠ 9 by decide))
  constructor
  · exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons read (.cons free1 (.cons free2 (.cons rfl (.nil _))))))))
  · apply SSA.FMap.ext_val
    funext k
    change (if k = 8 then none else if k = 9 then none else v.2.mem.val k) = none
    by_cases left : k = 8
    · simp [left]
    by_cases right : k = 9
    · simp [right]
    have out := outside (a := k) path (by intro i; cases i <;> assumption)
    change v.2.mem.val k = (if k = 9 then _ else if k = 8 then _ else none) at out
    simpa [left, right] using out

theorem conclude (ok : Ready pair tasks (fromSail m) fromRAV)
    (go : Execution Consume tasks ps spent) (path : Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v)) :
    ∃ q τ, Coupled u.1 u.2 v.1 v.2 cleanup q erasedHeap τ (finalData v.2) ∧
      q.site.pool.Done (value 2) ∧ τ.Done (value 2) ∧ (finalData v.2).mem = SSA.FMap.empty := by
  obtain ⟨tab, world, legacy, designated⟩ := frame ok go path
  obtain ⟨q, offers, done, table⟩ := Proofs.LegacyCode.finish legacy tab world
  obtain ⟨τ, req, ret⟩ := Proofs.DesignatedCode.finish designated
  obtain ⟨ans, mem⟩ := after_stores ok go path
  obtain ⟨_, _, _, _, inv⟩ := zip_trace ok go (project_trace path).1 (project_trace path).2
  obtain ⟨k, h⟩ := inv.backing
  obtain ⟨n, out⟩ := couple (h ▸ inv.agree) offers ⟨req, ans⟩
  have agree := out.forget.2.2.2
  rw [mem, SSA.RAV.erase_empty] at agree
  have bytes : (q.ledger.heap n).bytes = fun _ => none := by
    funext x
    have e := agree x
    change none = ((q.ledger.heap n).bytes x).map value at e
    cases eq : (q.ledger.heap n).bytes x with
    | none => rfl
    | some b => rw [eq] at e; cases e
  have eq : q.ledger.heap n = erasedHeap := congrArg₂ Alloc.Heap.mk bytes table
  rw [← h, eq] at out
  exact ⟨q, τ, out, done, ret, mem⟩

private theorem append {q r q' : Cut X} {h k h' : Alloc.Heap} {σ τ σ' : Pool X}
    {s z s' : Data} {es fs : List Event} (left : Coupled q h σ s es r k τ z)
    (right : Coupled r k τ z fs q' h' σ' s') : Coupled q h σ s (es ++ fs) q' h' σ' s' := by
  induction left with
  | nil => exact right
  | cons e o c r a _ ih => exact .cons e o c r a (ih right)

private theorem finish (pre : start m) (ok : Ready pair tasks (fromSail m) fromRAV)
    (go : Execution Consume tasks ps spent) (path : Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v)) :
    Finish ps u v := by
  obtain ⟨q, τ, tail, ret⟩ := conclude ok go path
  exact ⟨q, τ, tail, append (append pre (couple_trace ok.agree path)) tail, ret⟩

theorem full : Full ps ↔ Execution Consume tasks ps spent := by
  rw [shuffle_iff]
  dsimp only [Full, tasks, spent]
  simp [eq_comm]

/-- A single reached cut works for all interleavings, even when either full store trajectory
is supplied independently. Clock choices and allocator generations are never identified. -/
theorem bridge : ∃ m, start m ∧ ∀ ps, Full ps →
    (∃ us vs u v, Trace (CheckedStep pair) (fromSail m) ps us u ∧ Trace (RawStep pair) fromRAV ps vs v) ∧
    (∀ us vs u v, Trace (CheckedStep pair) (fromSail m) ps us u ∧ Trace (RawStep pair) fromRAV ps vs v ↔
      ∃ tr, Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.fst = us ∧
        tr.map Prod.snd = vs ∧ Finish ps u v) := by
  obtain ⟨m, pre, ok⟩ := enter
  refine ⟨m, pre, fun ps h => ?_⟩
  have go := full.1 h
  obtain ⟨u, v, tr, path, _⟩ := realize ok go
  refine ⟨⟨_, _, u, v, project_trace path⟩, fun us vs x y => ?_⟩
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨tr, trace, eq, eq', _⟩ := zip_trace ok go a b
    exact ⟨tr, trace, eq, eq', finish pre ok go trace⟩
  · rintro ⟨tr, path, rfl, rfl, _⟩
    exact project_trace path

theorem prefixes {bs : List (Finset Nat)} {vs : List (RAVState V)} :
    Trace Delta fromRAV bs vs v ↔ ∃ m ps ys tr u, start m ∧ Execution Consume tasks ps ys ∧
      labels ps = bs ∧ Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.snd = vs := by
  constructor
  · intro raw
    obtain ⟨m, pre, ok⟩ := enter
    obtain ⟨ps, ys, u, tr, go, eq, step, proj, _⟩ := (changing_iff ok closed).1 raw
    exact ⟨m, ps, ys, tr, u, pre, go, eq, step, proj⟩
  · rintro ⟨_, _, _, _, _, _, _, rfl, step, rfl⟩
    exact forget_workers (project_trace step).2

private theorem count (ps : List (Bool × Byte)) :
    ps.length = (stream true ps).length + (stream false ps).length := by
  induction ps with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨i, x⟩ := p
    cases i <;> simp [stream] at ih ⊢ <;> omega

/-- From the cut after the two forks, no ordering or issuer premise is needed
for three consecutive RAV steps which change history. -/
theorem three {bs : List (Finset Nat)} {vs : List (RAVState V)} (len : bs.length = 3) :
    Trace Delta fromRAV bs vs v ↔ ∃ m ps tr u, start m ∧ Full ps ∧ labels ps = bs ∧
      Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧ tr.map Prod.snd = vs ∧ Finish ps u v := by
  constructor
  · intro raw
    obtain ⟨m, pre, ok⟩ := enter
    obtain ⟨ps, ys, u, tr, go, eq, step, proj, _⟩ := (changing_iff ok closed).1 raw
    have n : ps.length = 3 := by
      rw [← eq] at len
      unfold labels at len
      simpa using len
    have a := congrArg List.length (shuffle_iff.1 go false)
    have b := congrArg List.length (shuffle_iff.1 go true)
    dsimp only [tasks] at a b
    simp at a b
    have sum := count ps
    have endp : ys = spent := by
      funext i
      apply List.eq_nil_of_length_eq_zero
      cases i <;> omega
    subst ys
    exact ⟨m, ps, tr, u, pre, full.2 go, eq, step, proj, finish pre ok go step⟩
  · rintro ⟨_, _, _, _, _, _, rfl, step, rfl, _⟩
    exact forget_workers (project_trace step).2

/-- All actual Sail observations among these tickets, even for invalid proposed payloads. -/
theorem checked_prefix : ∃ m, start m ∧ ∀ ps us u,
    Trace (CheckedStep pair) (fromSail m) ps us u ↔
      ∃ ys v tr, Execution Consume tasks ps ys ∧ Trace (Paired pair) (fromSail m, fromRAV) ps tr (u, v) ∧
        tr.map Prod.fst = us ∧ Ready pair ys u v := by
  obtain ⟨m, pre, ok⟩ := enter
  exact ⟨m, pre, fun _ _ _ => checked_recover ok (ends m)⟩

/-- Both schedules start from the same two live tickets without a reset. -/
theorem interleaved (h : Full ps) :
    ∃ q τ z, Coupled LegacyCode.source emptyHeap (SSA.RAGhostFree.target DesignatedCode.program) blank (word ps)
      q erasedHeap τ z ∧ q.site.pool.Done (value 2) ∧ τ.Done (value 2) ∧ z.mem = SSA.FMap.empty := by
  obtain ⟨m, _, all⟩ := bridge
  obtain ⟨⟨_, _, _, _, x, y⟩, matchBoth⟩ := all ps h
  obtain ⟨_, _, _, _, q, τ, _, path, ret⟩ := (matchBoth ..).1 ⟨x, y⟩
  exact ⟨q, τ, _, path, ret⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs
