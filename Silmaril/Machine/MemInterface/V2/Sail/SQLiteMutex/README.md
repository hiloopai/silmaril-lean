# SQLite mutexes over Sail memory

The public namespace is `Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex`.
The extension is independent of heap allocation. Its `api : Interface` has
`Op.alloc (id : Int)`, `enter`, `attempt` (try), `leave` and `free`.
A `Handle := Option Nat` names an opaque lifetime, with `none` for NULL.
Replies are respectively a handle, unit, a status, unit and unit.

For composition, `step` computes an outcome on `State T` alone. Successful
events carry an optional `Mutex.Op` for the first acquire or final release.
The `extra` handler composes these edges with `Mutex.Visibility`. Use
`Extension.sum I api` with a chosen base interface, or frame the state in
a larger product. The default representation assigns no heap bytes to a
mutex. A guarded alternative can reserve spans. No allocator internals,
byte layouts or callback addresses are required.

## References

* [SQLite mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
* [SQLite heap allocation contract](https://www.sqlite.org/c3ref/free.html)
* [SQLite 3.54.1 source](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
  SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
* [Sail mutex model](../Mutex/README.md) and [interface extensions](../Extension/README.md)
* Neel Krishnaswami, [*ssa-v2*](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
  revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
