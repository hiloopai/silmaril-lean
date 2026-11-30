module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.ReplyDispatch.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Reflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.ReplyDispatch.Replay

/-! # Replay reflection for a cyclic reply dispatch

The dispatch reply selects a protocol, which can either return through one of
two ordered exits or run the whole dispatch again with a new state. Three-event
successful traces, one for each dispatch tag, recover both protocols and the
dispatch label. Both arms in the canonical normal form use the same exit
labels. Administrative replay can split a term-level case underneath a Bit
bind before aligning the rows by CFG congruence.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery (Trace)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

theorem Spelling.written_typed {a : Schedule} (p : Spelling a) :
    ValueBranches [Bit] p.written Exits :=
  .cfg registers entry_typed (fun _ => p.body.region_typed id)

/-- Replay the literal checked body using the existing administrative
rules and default guarded CFG congruence at the original interface. -/
theorem Spelling.canonical_replay {a : Schedule} (p : Spelling a) :
    WithAdministrativeReturns.Eqv false [Bit] p.written a.canonical Exits :=
  canonical_replay_proof p

theorem Schedule.observe_canonical (a : Schedule) (g : Bool) :
    observe a.canonical g = iter a.round g :=
  observe_canonical_proof a g

theorem Spelling.observe_eq_iter {a : Schedule} (p : Spelling a) (g : Bool) :
    observe p.written g = iter a.round g :=
  (observe_eq_of_replay_proof p.canonical_replay g).trans (a.observe_canonical g)

theorem Spelling.accept_mem {a : Schedule} (p : Spelling a)
    (g tag x mid out payload : Bool) :
    (.ok ((a.select tag).result out (bit payload)), a.acceptWord g tag x mid out payload) ∈
      (observe p.written g).outcomes := by
  rw [p.observe_eq_iter]
  exact accept_mem_proof a g tag x mid out payload

/-- Every finite outcome contains the dispatch request and at least two
more requests. The original two-exit polls have two-event outcomes. -/
theorem Spelling.trace_length_ge {a : Schedule} (p : Spelling a) {g : Bool}
    {r : Except Bool Result} {w : Word} (h : (r, w) ∈ (observe p.written g).outcomes) :
    3 ≤ w.toList.length :=
  trace_length_proof a (p.observe_eq_iter g ▸ h)

/-- The erased execution really takes a backedge, issuing a new dispatch
request on the feedback payload before selecting an outward position. -/
theorem Spelling.backedge_mem {a : Schedule} (p : Spelling a)
    (g tag x next tag' x' mid out payload : Bool) :
    (.ok ((a.select tag').result out (bit payload)),
      a.repeatWord g tag x next * a.acceptWord next tag' x' mid out payload) ∈
      (observe p.written g).outcomes := by
  rw [p.observe_eq_iter]
  exact backedge_mem_proof a g tag x next tag' x' mid out payload

/-- The traces at a single input determine the whole certified dispatch. -/
theorem Spelling.schedule_eq_of_observe {a b : Schedule} (p : Spelling a) (q : Spelling b)
    (h : observe p.written false = observe q.written false) : a = b :=
  schedule_eq_of_round_observe_proof (congrArg (fun t : Trace Result => t.outcomes)
    ((p.observe_eq_iter false).symm.trans (h.trans (q.observe_eq_iter false))))

/-- Original ordered trace equality reflects to native replay between
the two literal CFGs in the administrative-return extension. -/
theorem Spelling.replay_iff_observe {a b : Schedule} (p : Spelling a) (q : Spelling b) :
    WithAdministrativeReturns.Eqv false [Bit] p.written q.written Exits ↔
      observe p.written = observe q.written :=
  ⟨fun h => funext (observe_eq_of_replay_proof h), fun h => by
    cases p.schedule_eq_of_observe q (congrFun h false)
    exact p.canonical_replay.trans q.canonical_replay.symm⟩

/-- Validity in the existing coherent shared-tensor, central-unit strong
Elgot Freyd class is equivalent to replay on these checked endpoints. -/
theorem Spelling.replay_iff_valid {a b : Schedule} (p : Spelling a) (q : Spelling b) :
    WithAdministrativeReturns.Eqv false [Bit] p.written q.written Exits ↔
      Valid p.written_typed.hasType q.written_typed.hasType :=
  ⟨fun h => valid_of_eqv false (ofAdministrativeReturns false h) _ _,
    fun h => (p.replay_iff_observe q).2 (funext (observe_eq_of_valid h))⟩

theorem Spelling.observe_iff_valid {a b : Schedule} (p : Spelling a) (q : Spelling b) :
    observe p.written = observe q.written ↔ Valid p.written_typed.hasType q.written_typed.hasType :=
  (p.replay_iff_observe q).symm.trans (p.replay_iff_valid q)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch
