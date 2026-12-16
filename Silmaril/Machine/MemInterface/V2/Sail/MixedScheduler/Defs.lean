module

public import Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms

/-!
# Mixed Sail requests at Neel Krishnaswami's SSA scheduler

New adapter for *ssa-v2*, `notes/concurrent/model.md` §5.5 and
`notes/concurrent/proofs-safety.md` K2, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open SSA.RAModelBridge (Scheduler)

abbrev Rights := Nat → Channel Nat

/-- A single transferable permission per byte. Idle permissions stay put.
Only a successful directed synchronization can move a permission. -/
def Transfer (o : Rights) (a : Action Nat) (n : Rights) : Prop :=
  match a with
  | .mem e => n = o ∧ ∀ x, Covers e x → o x = .thread e.thread
  | .sync t op => ∀ x, o x = n x ∨ op.edge t = (o x, n x)

variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Memory-independent control. Names remain reserved after join and destroy. -/
structure Site (X : Type) [SSA.Nom.Nominal Nat X] where
  pool : Scheduler Nat X
  known : Finset Nat

def site (c : SSA.RAModelBridge.Config Nat X) : Site X := ⟨c.pool, c.known⟩

/-- Creation and destruction are private ticks. Neither produces an HB edge. -/
inductive Local (root : Nat) : Site X → Nat → Site X → Prop
  | create {q : Site X} {i : SSA.Thr Nat} {k : Nat} {f : Nat → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ f) →
      k ∉ SSA.Nom.supp q.pool → k ∉ q.known →
      Local root q (SSA.Pool.tid root i)
        ⟨(q.pool.setTree i (f k)).setLock k .free, q.known ∪ {k}⟩
  | destroy {q : Site X} {i : SSA.Thr Nat} {k : Nat} {f : PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .destroy, k⟩ f) →
      q.pool.lk.val k = some .free →
      Local root q (SSA.Pool.tid root i) ⟨(q.pool.setTree i (f .unit)).dropLock k, q.known⟩

/-- The SSA checks are additional to Sail's lifecycle and mutex-owner checks.
Finish acknowledges an already ended tree. -/
inductive Issue (root : Nat) : Site X → Action Nat → Site X → Prop
  | mem {q : Site X} {e : XEvent Nat} {σ : Scheduler Nat X} :
      SchedulerRA.Issue root q.pool e σ → Issue root q (.mem e) ⟨σ, q.known⟩
  | fork {q : Site X} {i : SSA.Thr Nat} {a : Nat} {f : Nat ⊕ PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .fork, PUnit.unit⟩ f) →
      a ∉ SSA.Nom.supp q.pool → a ∉ q.known →
      Issue root q (.sync (SSA.Pool.tid root i) (.spawn a))
        ⟨(q.pool.setTree i (f (.inl a))).addThr a (f (.inr .unit)), q.known ∪ {a}⟩
  | join {q : Site X} {i : SSA.Thr Nat} {a : Nat} {f : PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .join, a⟩ f) → q.pool.JoinReady a →
      Issue root q (.sync (SSA.Pool.tid root i) (.join a))
        ⟨(q.pool.setTree i (f .unit)).dropThr a, q.known⟩
  | finish {q : Site X} {i : SSA.Thr Nat} {v : SchedulerRA.Tree X} :
      q.pool.tree i = some v → SSA.Ended v →
      Issue root q (.sync (SSA.Pool.tid root i) .finish) q
  | acquire {q : Site X} {i : SSA.Thr Nat} {k : Nat} {f : PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f) →
      q.pool.lk.val k = some .free →
      Issue root q (.sync (SSA.Pool.tid root i) (.acquire k))
        ⟨(q.pool.setTree i (f .unit)).setLock k .held, q.known⟩
  | release {q : Site X} {i : SSA.Thr Nat} {k : Nat} {f : PUnit → SchedulerRA.Tree X} :
      q.pool.tree i = some (SSA.Tree.node ⟨.inr .release, k⟩ f) →
      q.pool.lk.val k = some .held →
      Issue root q (.sync (SSA.Pool.tid root i) (.release k))
        ⟨(q.pool.setTree i (f .unit)).setLock k .free, q.known⟩

abbrev Cursor (X : Type) [SSA.Nom.Nominal Nat X] := Site X × Rights
abbrev State (X : Type) [SSA.Nom.Nominal Nat X] := Cursor X × Protocol.World Nat

/-- Ownership is checked at offer time, independently of memory feasibility. -/
def program (root : Nat) : Control.Program (Protocol.extended Nat) Nat (Cursor X) where
  silent q t r := Local root q.1 t r.1 ∧ r.2 = q.2
  issue q t cmd reply r := match cmd, reply with
    | .inl c, b => ∃ e, Control.Observes t c b e ∧
        Issue root q.1 (.mem e) r.1 ∧ Transfer q.2 (.mem e) r.2
    | .inr op, _ => Issue root q.1 (.sync t op) r.1 ∧ Transfer q.2 (.sync t op) r.2

abbrev Scheduled (root : Nat) (q : State X) (es : List (Action Nat)) (r : State X) :=
  Visible.Runs (Protocol.schedule (program root)) q es r

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
