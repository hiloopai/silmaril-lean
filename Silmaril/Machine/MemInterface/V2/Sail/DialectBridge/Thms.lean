module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fifo
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.History
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Race
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Program
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fault
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Finish
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Litmus

/-! # Sail and SSA memory dialects

See the [bridge guide](../DialectBridge.md) for the observation and guard contracts.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso raObs)
open RaceUB (Policy Action)
open RaceLadder (Model)
open Control (Program)
open Semantics.Operational (Outcome)
open BlockBridge (program)

section

variable {s s' : World} {b b' : FIFO} {es : List Cell} {u : Mem}

/-- Sequential consistency preserves the control table and final partial byte memory. -/
theorem sc_path (h : Execution SCStep s.heap (es.map sail) u)
    (hr : ∀ e ∈ es, ready s e) : (sc Byte).Path s (es.map ssa) { s with heap := u } :=
  Proofs.sc_path h hr

/-- Every such SSA path reflects to a byte execution. -/
theorem sc_recover (path : (sc Byte).Path s (es.map ssa) s') :
    Execution SCStep s.heap (es.map sail) s'.heap :=
  Proofs.sc_recover path

/-- Forwarding through a whole FIFO agrees byte for byte. -/
theorem view_eq (b : FIFO) (t : Nat) : viewMem (bytes b) t = b.view t :=
  Proofs.view_eq b t

/-- Transport even an undrained prefix, including every residual queue. -/
theorem tso_path {x : XState Nat} (h : Execution XWeakStep (bytes b) (es.map sail) x)
    (hr : ∀ e ∈ es, ready b.shared e) :
    ∃ c, (tso Byte).Path b (es.map ssa) c ∧ bytes c = x ∧ c.shared.control = b.shared.control :=
  Proofs.tso_path h hr

/-- At drained endpoints the partial heaps agree. -/
theorem tso_result (h : Execution XWeakStep (xembed s.heap) (es.map sail) (xembed u))
    (hr : ∀ e ∈ es, ready s e) : (MemoryDialects.tsoObs s).result (es.map ssa) { s with heap := u } :=
  Proofs.tso_result h hr

/-- Internal propagation becomes invisible Sail flushes. -/
theorem tso_recover (path : (tso Byte).Path s.embed (es.map ssa) b) :
    Execution XWeakStep (xembed s.heap) (es.map sail) (bytes b) :=
  Proofs.tso_recover path

end

/-- All MFENCE steps are retained. Sail view bounds may be stricter. -/
theorem ra_result {w : World} {es : List Cell} {s' : RA.State Nat}
    (run : Execution RA.Step (RA.initial w.heap) (es.map sail) s')
    (ok : ∀ e ∈ es, ready w e) :
    (raObs w).result (es.map ssa) { w with heap := RA.finalMem s' } :=
  Proofs.ra_result run ok

/-- Recover the release/acquire execution from SSA ranks on a fence-free word. -/
theorem ra_recover {w w' : World} {es : List Cell}
    (h : (raObs w).result (es.map ssa) w') (no : ∀ e ∈ es, unfenced e) :
    ∃ s, Execution RA.Step (RA.initial w.heap) (es.map sail) s ∧ RA.finalMem s = w'.heap :=
  Proofs.ra_recover h no

section

variable (p : Policy)

/-- The two ordinary race tests agree for both policies, including across fences. -/
theorem clean_iff (es : List Cell) :
    RaceUB.clean p [] ((es.map sail).map Action.mem) ↔ MemoryDialects.raceFree (policy p) (es.map ssa) :=
  Proofs.clean_iff p es

/-- The Sail offer test identifies exactly the first SSA race in a prescribed word. -/
theorem first_iff (pre : List Cell) (e : Cell) :
    MemoryDialects.FirstRace (policy p) (pre.map ssa) (ssa e) ↔
      RaceUB.clean p [] ((pre.map sail).map Action.mem) ∧
        RaceUB.detects p (((pre.map sail).map Action.mem).foldl RaceUB.record []) (.mem (sail e)) :=
  Proofs.first_iff p pre e

end

section

variable {Q : Type} {P : Program V2.X86.x86Interface Nat Q} {q q' : Q}
  {w : World} {es : List Cell} {u : Mem} {b : Model} {p : Policy}
  {prefixes : List (MemoryDialects.Event Byte) → Prop}

/-- Preserve control, replies, issue order and final heap for every Sail handler. -/
theorem runs (h : RaceLadder.Runs b P q q' w.heap (es.map sail) u)
    (ok : ∀ e ∈ es, ready w e) :
    Visible.Runs P.schedule q (es.map sail) q' ∧
      (observations b w).result (es.map ssa) { w with heap := u } :=
  Proofs.runs h ok

/-- A feasible endpoint with the same control schedule gives a Sail run. -/
theorem reflect (ctrl : Visible.Runs P.schedule q (es.map sail) q')
    (h : (observations b w).result (es.map ssa) { w with heap := u }) (no : reflects b es) :
    RaceLadder.Runs b P q q' w.heap (es.map sail) u :=
  Proofs.reflect ctrl h no

/-- All thread returns are those of the actual lowered LambdaSSA blocks. -/
theorem block_iff {start : Nat → BlockBridge.Cursor} {values : Nat → BlockBridge.Val}
    (ok : ∀ e ∈ es, ready w e) (no : reflects b es) :
    ⟨es.map sail, values, u⟩ ∈ BlockModels.base b start w.heap ↔
      BlockBridge.evaluates start (es.map sail) values ∧
        (observations b w).result (es.map ssa) { w with heap := u } :=
  Proofs.block_iff ok no

/-- SC and TSO are exact with fences. RA is exact on the unfenced fragment. -/
theorem runs_iff (ok : ∀ e ∈ es, ready w e) (no : reflects b es) :
    RaceLadder.Runs b P q q' w.heap (es.map sail) u ↔
      Visible.Runs P.schedule q (es.map sail) q' ∧
        (observations b w).result (es.map ssa) { w with heap := u } :=
  ⟨fun h => runs h ok, fun h => reflect h.1 h.2 no⟩

/-- Every base behaviour also survives the prefix-preserving SSA full UB dialect. -/
theorem base_to_full (h : RaceLadder.Runs b P q q' w.heap (es.map sail) u)
    (ok : ∀ e ∈ es, ready w e) :
    MemoryDialects.fullUB w (es.map ssa) { w with heap := u } :=
  MemoryDialects.full_ra_iff.mp (.inl (runs (RaceLadder.base_to_ra h) ok).2)

/-- A reachable racing offer has a legal successful race in the same SSA dialect. -/
theorem fault_bad (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (hit : RaceLadder.Fault b p P q w.heap) : bad P q b p w :=
  Proofs.fault_bad cov adm hit

/-- Reflect successful races. Full conflicts need no fence restriction. -/
theorem bad_fault (hit : bad P q b p w)
    (no : p = .writesOnly → ∀ (xs : List Cell) d, Visible.Runs P.schedule q (xs.map sail) d → reflects b xs) :
    RaceLadder.Fault b p P q w.heap :=
  Proofs.bad_fault hit no

/-- Control words determine their common-cell representation uniquely. -/
theorem sail_injective : Function.Injective sail :=
  Proofs.sail_injective

/-- Compare whole-program may-UB and finite endpoints. Full UB permits fences.
WW needs no read-reply receptiveness. -/
theorem checked_iff (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (no : p = .writesOnly → ∀ (xs : List Cell) d, Visible.Runs P.schedule q (xs.map sail) d → reflects b xs) :
    RaceLadder.Checked b p P q q' w.heap (es.map sail) u ↔ bad P q b p w ∨
      (Visible.Runs P.schedule q (es.map sail) q' ∧
        (observations b w).result (es.map ssa) { w with heap := u }) :=
  Proofs.checked_iff cov adm no

/-- A legal SSA race admits all final words and outcomes, even before drainage. -/
theorem bad_allows (h : bad P q b p w) (incl : ∀ xs, legal P q xs → prefixes xs)
    (xs : List (MemoryDialects.Event Byte)) (o : Outcome Mem) : allows b p w prefixes xs o :=
  Proofs.bad_allows h incl xs o

/-- Append legal synchronization to discharge the SSA thread-termination test. -/
theorem checked_allows (h : RaceLadder.Checked b p P q q' w.heap (es.map sail) u)
    (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (incl : ∀ xs, legal P q xs → prefixes xs) (xs : List (MemoryDialects.Event Byte))
    (close : Visible.Runs P.schedule q (es.map sail) q' →
      prefixes (es.map ssa ++ xs) ∧ (∀ e ∈ xs, ∃ t op, e = .sync t op) ∧
        (sc Byte).Finishes { w with heap := u } xs (.returned u)) :
    allows b p w prefixes (es.map ssa ++ xs) (.returned u) :=
  Proofs.checked_allows h cov adm incl xs close

end

/-- Two ordered MFENCEs pass a store to the second Sail worker. SSA allows a stale reply. -/
theorem fence_gap : (∀ e ∈ fenced, ready workers e) ∧
    (MemoryDialects.raObs workers).feasible (fenced.map ssa) ∧
    ¬ ∃ s, Execution RA.Step (RA.initial workers.heap) (fenced.map sail) s :=
  Proofs.fence_gap

/-- Two actual LambdaSSA store blocks trigger write/write UB in both systems. -/
theorem writers_fault :
    bad program writers .sc .writesOnly workers ∧
    RaceLadder.Fault .sc .writesOnly program writers workers.heap :=
  Proofs.writers_fault

/-- The SSA prefix-preserving completion cannot represent global may-UB on an empty log. -/
theorem completion_gap :
    RaceLadder.Checked .sc .writesOnly program writers writers workers.heap [] (workers.put 0 42).heap ∧
    ¬ (MemoryDialects.scObs workers).completed .writes [] (workers.put 0 42) :=
  Proofs.completion_gap

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge
