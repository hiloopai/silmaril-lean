module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Fifo.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Fifo

/-!
# SC as immediate flushing on the FIFO TSO machine: theorems

The SC heap step `Silmaril.Memory.SC.Step` is exactly the FIFO machine
(`Silmaril.X86.MemoryModel.SparcTsoFifo.TStep`) run from empty buffers with every
buffered write flushed immediately (`flushImm`). Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Fifo`.

PROVED (standard axioms only):

* `exec_flushImm_iff`: from `embed h`, the actions `flushImm e` run to `s'` iff
  `SC.Step h e h'` and `s' = embed h'`: loads read memory, a store is enqueued then
  flushed, and a fence is `δ`.
* `exec_flatMap_flushImm_iff`: the same for traces; immediately flushed machine runs
  from empty buffers end with empty buffers and are exactly SC executions.
* `eraseBuf_flatMap_flushImm`: deleting buffer writes from the flushed actions gives
  `es.map eventAct`, the program-order labels of the SC bridge (`SCLinearization`).
* `observe_flushImm`: the observable machine events are the loads and stores.

Not covered: the machine's own `fence` event (no `TStep` action; `fence t` maps to
`δ`, which needs no drain because buffers are empty), RMW, and the footprint
executions `Exec(c)` of §3.4, which are not yet defined.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoFifo

universe u

variable {Tid Addr Val : Type u}

theorem exec_flushImm_iff [DecidableEq Tid] [DecidableEq Addr] {h : Addr → Val}
    {e : Silmaril.Memory.Event Tid Addr Val}
    {s' : Silmaril.X86.MemoryModel.Tso.State Tid Addr Val} :
    Silmaril.Memory.Execution TStep (Silmaril.Memory.TSO.embed h) (flushImm e) s' ↔
      ∃ h', Silmaril.Memory.SC.Step h e h' ∧ s' = Silmaril.Memory.TSO.embed h' :=
  Proofs.exec_flushImm_iff

/-- **Immediate-flush embedding.** SC executions are exactly the FIFO machine runs of
the immediately flushed actions from empty buffers. -/
theorem exec_flatMap_flushImm_iff [DecidableEq Tid] [DecidableEq Addr] {h : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)}
    {s' : Silmaril.X86.MemoryModel.Tso.State Tid Addr Val} :
    Silmaril.Memory.Execution TStep (Silmaril.Memory.TSO.embed h) (es.flatMap flushImm) s' ↔
      ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' ∧
        s' = Silmaril.Memory.TSO.embed h' :=
  Proofs.exec_flatMap_flushImm_iff

theorem eraseBuf_flushImm (e : Silmaril.Memory.Event Tid Addr Val) :
    eraseBuf ((flushImm e).map Prod.snd) = [eventAct e] :=
  Proofs.eraseBuf_flushImm e

theorem eraseBuf_flatMap_flushImm (es : List (Silmaril.Memory.Event Tid Addr Val)) :
    eraseBuf ((es.flatMap flushImm).map Prod.snd) = es.map eventAct :=
  Proofs.eraseBuf_flatMap_flushImm es

theorem observe_flushImm (e : Silmaril.Memory.Event Tid Addr Val) :
    observe (flushImm e) =
      match e with
      | .fence _ => []
      | e => [e] :=
  Proofs.observe_flushImm e

end Silmaril.X86.MemoryModel.SparcTsoSC
