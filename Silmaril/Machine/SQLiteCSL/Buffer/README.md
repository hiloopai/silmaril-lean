# Resizing a protected SQLite allocation

New Silmaril application of the safety and frame ideas in
**Neel Krishnaswami**'s *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`, `notes/concurrent/model.md`
§§5.7–5.8. See the [SQLite authors' allocation contract](https://sqlite.org/c3ref/free.html),
[Sail allocation profiles](../../MemInterface/V2/Sail/Alloc/README.md)
and [mutex rules](../Mutex/README.md). The staging and locking policy
is a client of the public C API. It is not an implementation claim
about the allocator's internal locks.

Build with `lake build --wfail +Silmaril.Machine.SQLiteCSL.Buffer.Thms`.

* `Box.ready` requires a valid allocation table and release authority
  for the saved pointer, which may be NULL. It does not require the
  bytes to be initialized. `owns` packages the entire arena and
  registers into a single immutable value at one logical slot.
* `apply_rule` derives the owner guard from a positive depth ticket
  and preserves arbitrarily many other arena slots and tickets.
  The operation must return normally for every possible choice.
* `resize_result`, `resize_normal` and `realloc64` cover any
  64-bit request and every choice under Sail's SQLite policy.
  `Resized` distinguishes freeing on zero, retaining both original
  heap and saved pointer on positive-size failure, and success.
  Success returns a fresh writable allocation with 8-byte alignment,
  the snapshot prefix up to the lesser of old capacity and requested
  size, and a permanently dead old generation. A NULL input behaves
  as malloc64. The most recent reply can be NULL even if the saved
  pointer remains live. The client must not reuse old aliases on success.
* `release_result` and `release_normal` give retirement and clearing.
  `guarded_resize`, `guarded_free`, `resize_and_free` and
  `Institution.satisfied` prove direct and institutional contracts.
  `initial_pair` supplies a compatible global store when the mutex is
  idle, thread IDs differ and the data slot lies below the ticket area.

Every participant reads the current pointer inside the same critical
section. These proofs provide fault freedom and invariant restoration
via `Process.Triple.sound`. They permit both serialization orders.
They use atomic allocator calls and exclude unsynchronized edits,
pinned mutex storage inside the allocator arena, and weak memory.
An arena is the unit of inter-thread ownership here. Individual byte
ranges within it need separate rules for finer framing.
