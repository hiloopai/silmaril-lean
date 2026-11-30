module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Replay
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.Reflection

/-! # Replay of a written cyclic source with two ordered exits

The first request can repeat at the one header, carrying the actual reply
payload. Its other arm issues a second request whose two replies select
distinct outward positions. Both outward payloads have type Bit.

The shortest successful observations have two events. They recover the
two request labels and the repeat arm, and the returned position
determines the exit routing. Native row normalization aligns the written
bodies under the guarded CFG congruence. Reflection uses this particular
poll protocol and the existing four-reply model.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery (signature Trace)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (packedReadbackRep)

theorem entry_typed : ValueBranches [Bit] entry (List.ofFn registers ++ Exits) :=
  entry_typed_proof

theorem Spelling.row_typed {a : Poll} (p : Spelling a) :
    ValueBranches [Bit, Bit] (p.body.region id) (List.ofFn registers ++ Exits) :=
  row_typed_proof p

theorem Spelling.written_typed {a : Poll} (p : Spelling a) :
    ValueBranches [Bit] p.written Exits :=
  written_typed_proof p

/-- Align the literal row to the canonical body under the original
feedback label. -/
theorem Spelling.canonical_replay {a : Poll} (p : Spelling a) :
    Eqv false [Bit] p.written a.canonical Exits :=
  canonical_replay_proof p

/-- The written loop also has the existing packed dispatcher readback,
decoded at both original ordered exits. -/
theorem Spelling.packed_replay {a : Poll} (p : Spelling a) :
    Eqv false [Bit] p.written
      ((packedReadbackRep registers (tagExits_entry registers entry_typed)
        (tagExits_row registers (fun _ => p.row_typed))).val.lsubst (fun _ => unpackExits Exits)) Exits :=
  retraction false registers entry_typed (fun _ => p.row_typed)

/-- Native replay preserves the original ordered observation. -/
theorem observe_eq_of_eqv {r s : Region signature.Instr} (h : Eqv false [Bit] r s Exits) (g : Bool) :
    observe r g = observe s g :=
  observe_eq_of_eqv_proof h g

/-- Categorical validity implies equality in the ordered trace model,
which satisfies the coherence and tensor assumptions of `Valid`. -/
theorem observe_eq_of_valid {r s : Region signature.Instr}
    {hr : HasType [Bit] r Exits} {hs : HasType [Bit] s Exits} (h : Valid hr hs) (g : Bool) :
    observe r g = observe s g :=
  observe_eq_of_valid_proof h g

theorem Poll.observe_canonical (a : Poll) (g : Bool) :
    observe a.canonical g = iter a.round g :=
  observe_canonical_proof a g

/-- The actual written entry and row execute the reference round under
feedback, preserving the ordered outward position. -/
theorem Spelling.observe_eq_iter {a : Poll} (p : Spelling a) (g : Bool) :
    observe p.written g = iter a.round g :=
  (observe_eq_of_eqv p.canonical_replay g).trans (a.observe_canonical g)

/-- A terminating round reaches the position chosen by the second reply. -/
theorem Spelling.accept_mem {a : Poll} (p : Spelling a) (g pl tag payload : Bool) :
    (.ok (a.result tag (bit payload)), FreeMonoid.of (event a.first g (!a.repeatRight, pl)) *
      FreeMonoid.of (event a.second pl (tag, payload))) ∈ (observe p.written g).outcomes := by
  rw [p.observe_eq_iter]
  exact accept_mem_proof a g pl tag payload

/-- A repeat issues the first request again with the carried reply before
reaching an outward exit. -/
theorem Spelling.backedge_mem {a : Poll} (p : Spelling a) (g again pl tag payload : Bool) :
    (.ok (a.result tag (bit payload)), FreeMonoid.of (event a.first g (a.repeatRight, again)) *
      (FreeMonoid.of (event a.first again (!a.repeatRight, pl)) *
        FreeMonoid.of (event a.second pl (tag, payload)))) ∈ (observe p.written g).outcomes := by
  rw [p.observe_eq_iter]
  exact backedge_mem_proof a g again pl tag payload

/-- Already at the false input, a shortest terminating observation fixes
the canonical poll. -/
theorem Spelling.poll_eq_of_observe {a b : Poll} (p : Spelling a) (q : Spelling b)
    (h : observe p.written false = observe q.written false) : a = b :=
  poll_eq_of_round_observe_proof (congrArg (fun x : Trace Result => x.outcomes)
    ((p.observe_eq_iter false).symm.trans (h.trans (q.observe_eq_iter false))))

/-- Original ordered trace equality reflects to native replay between the
two literal cyclic regions in the existing table-packing quotient. -/
theorem Spelling.replay_iff_observe {a b : Poll} (p : Spelling a) (q : Spelling b) :
    Eqv false [Bit] p.written q.written Exits ↔ observe p.written = observe q.written :=
  ⟨fun h => funext (observe_eq_of_eqv h), fun h => by
    cases p.poll_eq_of_observe q (congrFun h false)
    exact p.canonical_replay.trans q.canonical_replay.symm⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
