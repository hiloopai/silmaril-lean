module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.BoundedCalls

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls

open Core CoreAdapter Continuation ActionCache Generic.GuardJoin Occurrence

variable {p : TypedProfile.FileProjection} (lib : Library p)

/-- An old count of ten cuts the next pure call. Expansion failures
under the limit are separate from depth exhaustion. -/
theorem cutoff (c : Call) :
    one lib c = .error .cutoff ↔ 10 ≤ c.stack.count (key c.name) :=
  Proofs.cutoff lib c

/-- A call registers after descending through its actual substituted body. -/
theorem call_step (c : Call) (m : Nat) (rs : List (Entry lib))
    (h : descend lib c.effect (m+1) c.stack c.occurrence c.expr = .ok rs) :
    ∃ r below, one lib c = .ok r ∧ r.call = c ∧
      descend lib c.effect m r.inside (child c.occurrence 0) r.body = .ok below ∧ rs = below ++ [r] :=
  Proofs.call_step lib c m rs h

variable {fuel n : Nat} (q : Selected p fuel) (a : EndOf q n)

/-- Every action-cache visit for either valuation was scanned in order.
The result has no repeated effect and pure path pair. -/
theorem covered (rs : List (Entry lib)) (h : scan lib q a = .ok rs) (b : Bool) :
    ∃ vs batches, visits (Replay.scope q a b) (walkFuel q n) [] q.source = some vs ∧
      List.Forall₂ (fun v batch => visit lib q a v = .ok batch) vs batches ∧
      batches.flatten = rs ∧ (positions lib rs).Nodup :=
  Proofs.covered lib q a rs h b

/-- Apply to an admission’s reader log. At every logged call expression
the original occurrence supplier replays the certified expansion. -/
theorem permissions (rs : List (Entry lib)) :
    ∃ u, inputs lib q a rs = some u ∧ u.uid = uid ∧ u.underLimit = true ∧
      ∀ r ∈ rs, r.call.stack.count (key r.call.name) < 10 ∧
        r.inside = key r.call.name :: r.call.stack ∧ r.inside.tail = r.call.stack ∧
        u.pureExpand r.call.effect r.call.occurrence r.call.expr = some r.body :=
  Proofs.permissions lib q a rs

/-- The run and save expansions have different paths. Only the converter
inside the run inherits the active label. -/
theorem virtual_children (b : Bool) :
    let root := q.body.spine.readerPath
    let run := root ++ [0,1,0,1]
    let save := root ++ [1]
    (Replay.scope q a b).expansion run = some (entries q a).run ∧
    (Replay.scope q a b).expansion save = some (entries q a).save ∧
    stackAt q a (child run 0) = some [key (.sym a.ctl.runLabel)] ∧
    stackAt q a (child save 0) = some [] :=
  Proofs.virtual_children q a b

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls
