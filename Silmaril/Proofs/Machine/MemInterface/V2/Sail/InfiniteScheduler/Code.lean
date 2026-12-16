module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Syntax

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Issue Local)
open _root_.SSA (St Thr)
open SSA.Pool (tid)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {s z : Site X} {i : Thr Nat} {w v : Protocol.World Nat}
  {held : Bool} {a : Sig.Act} {f : Sig.R a → SchedulerRA.Tree X}

omit [SSA.Nom.Nominal Nat X] in
theorem protected_node :
    Protected lock held (SSA.Tree.node a f) ↔
      (dataNode a.kind → held) ∧ ∀ r, Protected lock (after lock held a.kind a.arg) (f r) := by
  constructor
  · intro h
    exact ⟨(h 1 a f rfl).1, fun r n => (h (n + 1) a f rfl).2 r⟩
  · rintro ⟨req, cont⟩ (_|n)
    · trivial
    · intro b g eq
      cases SSA.Tree.node_act_inj eq
      cases SSA.Tree.node_inj eq
      exact ⟨req, fun r => cont r n⟩

omit [SSA.Nom.Nominal Nat X] in
theorem protected_ret (x : X) : Protected lock held (SSA.Tree.ret x) := by
  rintro (_|n)
  · trivial
  · exact fun a f eq => (SSA.Tree.ret_ne_node x a f eq).elim

theorem initial (reserved : root ∈ s.known) (alone : s.pool.thr.dom = ∅)
    (check : Protected lock false s.pool.main.1) : Invariant root lock (s, w) := by
  refine ⟨reserved, by simp [alone], ?_⟩
  rintro (j|u) t ht
  · have inPool := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨t, ht⟩)
    simp [alone] at inPool
  · exact ⟨false, Option.some.inj ht ▸ check, by simp⟩

theorem access {e : XEvent Nat} (inv : Invariant root lock (s, w)) (h : Issue root s (.mem e) z) :
    w.owner lock = some e.thread := by
  cases h with
  | mem go =>
    cases go with
    | read node | write node =>
      obtain ⟨_, ok, own⟩ := inv.2.2 _ _ node
      exact own ((protected_node.mp ok).1 rfl)

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
