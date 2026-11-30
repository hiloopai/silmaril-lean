module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.DelimitedTree.Paths
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.DelimitedTree.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Execution

/-! # Reflection for certified finite delimited trees

The first request reads the state and is the only marked request in a
round. An exit leaf supplies a terminating run from each state. Hence a
complete trace can show every one-round path, and the next marked event
resolves both the boundary and the feedback payload. The ordered leaf
indices are kept in the original trace observations.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

/-- A run of the exact-sum iterator step reads back to the ordered leaf
and the newest Bit along its entire one-round event word. -/
theorem Body.step_mem (a : Body) (g : Bool) (z : Except Bool Result ⊕ Bool) (w : Word) :
    (z, w) ∈ (Silmaril.Elgot.ExceptT.body a.round g).outcomes ↔
      ∃ out x, a.follow g w.toList = some (out, x) ∧
        z = Silmaril.Elgot.ExceptT.distribute (.ok (leaf out x)) :=
  step_mem_proof a g z w

theorem Body.eq_of_iter {a b : Body} {g : Bool} (h : iter a.round g = iter b.round g) : a = b :=
  body_eq_of_iter_proof h

theorem Body.observe_canonical (a : Body) (g : Bool) :
    observe a.canonical g = iter a.round g :=
  observe_canonical_proof a g

theorem Spelling.written_typed {a : Body} (p : Spelling a) :
    ValueBranches [Bit] p.written Exits :=
  .cfg registers entry_typed (fun _ => p.body.region_typed id)

/-- Replay the two typed endpoints under the original feedback label. -/
theorem Spelling.canonical_replay {a : Body} (p : Spelling a) :
    WithAdministrativeReturns.Eqv false [Bit] p.written a.canonical Exits :=
  canonical_replay_proof p

theorem Spelling.observe_eq_iter {a : Body} (p : Spelling a) (g : Bool) :
    observe p.written g = iter a.round g :=
  (observe_eq_of_replay_proof p.canonical_replay g).trans (a.observe_canonical g)

theorem Spelling.body_eq_of_observe {a b : Body} (p : Spelling a) (q : Spelling b) {g : Bool}
    (h : observe p.written g = observe q.written g) : a = b :=
  Body.eq_of_iter ((p.observe_eq_iter g).symm.trans (h.trans (q.observe_eq_iter g)))

/-- Even one initial Bit suffices for the certified newest-Bit grammar. -/
theorem Spelling.replay_iff_observe_at {a b : Body} (p : Spelling a) (q : Spelling b) (g : Bool) :
    WithAdministrativeReturns.Eqv false [Bit] p.written q.written Exits ↔ observe p.written g = observe q.written g :=
  ⟨fun h => observe_eq_of_replay_proof h g, fun h => by
    cases p.body_eq_of_observe q h
    exact p.canonical_replay.trans q.canonical_replay.symm⟩

theorem Spelling.replay_iff_observe {a b : Body} (p : Spelling a) (q : Spelling b) :
    WithAdministrativeReturns.Eqv false [Bit] p.written q.written Exits ↔ observe p.written = observe q.written :=
  ⟨fun h => funext (observe_eq_of_replay_proof h), fun h =>
    (p.replay_iff_observe_at q false).2 (congrFun h false)⟩

theorem Spelling.replay_iff_valid {a b : Body} (p : Spelling a) (q : Spelling b) :
    WithAdministrativeReturns.Eqv false [Bit] p.written q.written Exits ↔
      Valid p.written_typed.hasType q.written_typed.hasType :=
  ⟨fun h => valid_of_eqv false (ofAdministrativeReturns false h) _ _,
    fun h => (p.replay_iff_observe_at q false).2 (observe_eq_of_valid h false)⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree
