module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifo.Defs

/-!
# SC as immediate flushing on the FIFO TSO machine: definitions

Each SC event becomes the tagged actions of `Silmaril.X86.MemoryModel.SparcTsoFifo.TStep`
(Kavanagh–Brookes, arXiv:1711.00931v4, §3.3 actions on the FIFO store-buffer machine)
that perform it with the issuing thread's buffer flushed immediately:

| SC event | tagged actions |
| --- | --- |
| `load t x v` | `(t, x = v)` |
| `store t x v` | `(t, x̄ := v)`, then `(t, x := v)` (enqueue, then flush the head) |
| `fence t` | `(t, δ)` (no transition; the machine's `fence` event has no `TStep` action) |

`eraseBuf` deletes buffer writes from a list of actions, the list form of the paper's
`U` (Lemma 4.1) on linear pomsets; on `flushImm e` it returns `[eventAct e]`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u

variable {Tid Addr Val : Type u}

/-- An SC event as thread-tagged actions with its write flushed immediately. -/
def flushImm : Silmaril.Memory.Event Tid Addr Val → List (Tid × Act Addr Val)
  | .load t x v => [(t, .read x v)]
  | .store t x v => [(t, .bufWrite x v), (t, .write x v)]
  | .fence t => [(t, .skip)]

/-- Not a buffer write. -/
def Act.notBuf : Act Addr Val → Bool
  | .bufWrite _ _ => false
  | _ => true

/-- Delete the buffer writes of a list of actions. -/
def eraseBuf (Λ : List (Act Addr Val)) : List (Act Addr Val) := Λ.filter Act.notBuf

end Silmaril.X86.MemoryModel.SparcTsoSC
