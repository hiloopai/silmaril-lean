module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Streams

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open _root_.SSA
open RaceUB
open MixedScheduler (Issue site)

private theorem main : bottomStart.pool.tree Thr.main = some ⊥ :=
  St.tree_init_main ⟨∅, fun π _ => SSA.Tree.smul_bot π⟩

private theorem only_bottom {i : Thr Nat} {v : SchedulerRA.Tree PUnit}
    (node : bottomStart.pool.tree i = some v) : v = ⊥ := by
  cases i with
  | inr => exact Option.some.inj (node.symm.trans main)
  | inl j =>
    have mem := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨v, node⟩)
    simp [bottomStart, St.thr_init, FMap.empty] at mem

private theorem impossible {i : Thr Nat} {b : Sig.Act} {f : Sig.R b → SchedulerRA.Tree PUnit}
    (node : bottomStart.pool.tree i = some (SSA.Tree.node b f)) : False :=
  SSA.Tree.bot_ne_node b f (only_bottom node).symm

private theorem no_issue {a : Action Nat} {z : MixedScheduler.Site PUnit}
    (h : Issue 0 (site bottomStart) a z) : False := by
  cases h with
  | mem st =>
    cases st with
    | read node | write node => exact impossible node
  | finish node ended => exact not_ended_bot (only_bottom node ▸ ended)
  | fork node _ _ | join node _ | acquire node _ | release node _ => exact impossible node

theorem bottom_obstruction :
    RAModelBridge.Diverges 0 bottomStart ∧
      (Std.model Nat).Mt.withSched.Diverges (SSA.run bottomStart.pool) bottomStart.mem.heap ∧
      ∀ w z y, ¬ (Protocol.schedule (raw 0)).Tr (site bottomStart, w) z y := by
  refine ⟨⟨(· = bottomStart), rfl, ?_⟩, ?_, ?_⟩
  · rintro _ rfl; exact .inl ⟨_, main⟩
  · apply SSA.Machine.diverges_of_poolDiverges SSA.Std.mt_equivariant
    refine ⟨fun σ _ => σ = bottomStart.pool, rfl, ?_⟩
    rintro _ _ rfl; exact .inl ⟨_, main⟩
  · intro w z y step
    cases z with
    | env => exact step.1.2
    | silent =>
      have st := step.1.1
      change MixedScheduler.Local 0 (site bottomStart) _ y.1 at st
      generalize y.1 = r at st
      cases st with
      | create node _ _ | destroy node _ => exact impossible node
    | effect =>
      obtain ⟨cmd, _, go, _⟩ := step.1
      cases cmd with
      | inl => obtain ⟨_, _, st⟩ := go; exact no_issue st
      | inr => exact no_issue go

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
