# Atomic locations in SSA and Sail

**Neel Krishnaswami** designed the atomic stage of *ssa-v2*. The reference
is `notes/concurrent/ra/cas.md` §§1–3 and §8.2 item 5, table (8), at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. See the
[original pin and third-party credits](../../../../NOTICES/KrishnaswamiSSA/README.md).
The [word comparison][word] and its proofs are new to Silmaril.

## Four operations on one shared location

A cell records a fraction, a protocol family `Q`, and the beginning of
the history. The assertion `atE` hides that timestamp. Each formula
`Q(v)` describes a resource associated with value `v`. A resource
taken by the operation becomes available to the caller. A resource put
by the operation must come from what was taken together with the caller's
frame. These are logical transfers, separate from the returned bits.

| Operation | Required ownership | Reply and resulting ownership | Take → put |
| --- | --- | --- | --- |
| `alloc_at(w)` | Empty. Every `Q(u)` must be precise. | Fresh name `l`, whole cell for `Q` | Empty → `Q(w)` |
| `cas(l,w,d)` | Any fraction of the cell | Same fraction. Right unit on success, left `y ≠ w` on mismatch with `Q(y)` satisfiable | Success takes `Q(w)` and puts `Q(d)`. Mismatch transfers nothing. |
| `xchg(l,d)` | Any fraction | Same fraction and old value `y` | `Q(y)` → `Q(d)` |
| `unshare(l)` | Whole cell | Old value `y` and ordinary heap ownership `l ↦ y` | `Q(y)` → empty |

## Relating word steps

Import `Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms`.
In `Silmaril.Machine.MemInterface.V2.Sail.CASStage`, pair one nominal
location with one aligned, in-range [Sail word][atomic]. `encode` embeds
its unsigned 32 bits in `Val.num` injectively. `reply` converts the old
word into SSA's tagged result. `Step` uses the actual
[atomic RA machine][machine], with no fresh names. Either Sail exchange
maps to SSA exchange.

* `Agrees` requires a mapped word and a consecutive nominal history
  whose last value encodes that word. The caller must have seen at least
  the first timestamp.
* `lift_sc`, `lift_tso` and `lift_ra` construct a source step and restore
  agreement. The first timestamp stays fixed and the caller's view grows.
  TSO uses the shared heap at the locked step, with the issuer's FIFO
  empty. RA uses the actual four-byte coherence test and final memory.
* `read_of_step` recovers the shared old word for every writing step.
  On mismatch it suffices that the observer has caught up to the last
  timestamp. `ra_reply_iff` gives the exact test on a ready Sail word
  even for observers that are behind.

The [client][client] proves that SSA can both fail and succeed from one
state after two updates. No Sail RA state admits both old-word replies
for that command. See [CAS outcomes](cas-outcomes.md) for the history.

## When does visibility match?

For the latest-message outcome constructed by the bridge, `LatestViews`
records the source thread view and the new last publication. Consider a
payload outside the word and a source name distinct from the lock word.
Suppose their incoming thread timestamps agree at `v` and their prior
publications agree at `p`. Write `j = max(v,p)`.

| Operation | SSA thread, publication | Sail RA thread, publication | Both agree exactly when |
| --- | --- | --- | --- |
| Successful CAS or acquire exchange | `j, j` | `j, p` | `v ≤ p` |
| Release exchange | `j, j` | `v, j` | `p ≤ v` |
| Latest CAS mismatch | `j, p` | `v, p` | `p ≤ v` |

`payload_iff` proves the last column pointwise. Thus matching words alone
is insufficient for transferring arbitrary payload assertions. The comparison
does not identify the machines' timestamps, events, or whole executions.
Allocation and unshare change ownership and lifetime. Neither is an
`AtomicWord` command. The bridge assumes the association of an allocated
word with a name and does not implement either lifecycle transition.

## Reproduce the comparison

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-stage/Word.lean
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
```

[word]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/CASStage/Thms.lean
[atomic]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/AtomicWord/README.md
[machine]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Act/Defs.lean
[client]: ../../../../tests/ssa/cas-stage/Word.lean
