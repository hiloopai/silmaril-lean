module

public import Silmaril.X86.MemEvent.Defs

/-!
# Store-buffer entries of x86 steps

Under `tso`, a buffered plain step with access list `es` appends `writesOf es m` to its
thread's store buffer: **one entry per store event** (`store` or `rmw`), in event order, each
entry carrying all the bytes of its event. The number of entries a step enqueues is therefore
`storeCount es`, a count of events, not of bytes. A locked or fencing step (`barrier`) and a
step with no access list enqueue nothing: `tso` runs them on a drained buffer and writes the
shared memory directly.

`Entries/Thms` proves that every plain step of the fetch-aware x86 process `mtX X.withAccF`
enqueues at most one entry, and instantiates `Drf/Reorder/Single`'s SC transfer with it.

An entry is a unit of the **model**: `tso` flushes it to memory in one silent step. That is
not a claim about hardware. The SDM guarantees single-copy atomicity only for naturally
aligned accesses of at most eight bytes (`MemEvent.Event.singleCopy`). A misaligned store, a
16-byte SSE store, or a store crossing a cache line is one entry here but need not reach memory
at once on a real core. The SC transfer is about the `tso` model, not hardware.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86.MemEvent (Event)

/-- The number of store events (`store` or `rmw`) of an access list: the number of `tso`
store-buffer entries a buffered step with this list enqueues. -/
def storeCount (es : List Event) : Nat := es.countP fun e => e.kind.writes

end Silmaril.Process.Mt.X86
