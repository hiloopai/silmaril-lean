# Removing a cached name from an SC pool

**Neel Krishnaswami** designed the standard SC heap, pool semantics and
run order in *ssa-v2*. His [token and heap laws][laws] (F) and (V)
appear in `lean/SSA/SC/{Thread/PoolTokNamed,Std/TokNamed}.lean` and
`notes/concurrent/refinement.md` §4.15 at
`cd7d3314710bc0bb2a140bbb4a6c12b79718d731`. See the [source notice][notice].
The support equalities, simultaneous edit, lifetime argument and receipt
proof below are original Silmaril work on (NI) in that section. The T4
question here is distinct from the invariant safety rules in §7.14.

**A formula determines which names can be removed.** In a good, finitely
supported table, a patch can clear every transferable copy of a name
`w` exactly when every slot containing it is selected and
no free or stopped entry's formula mentions it. Clearance alone requires
no share. Realizing the edit in a live pool and inferring a receipt by
a source thread have additional, different premises.

Import [`Silmaril.SSA.RoundNames.PayloadSwap.Thms`][api].
The [definitions][defs] and statements are in
`SSA.Pool.RoundNames.PayloadSwap`. [RoundNames][names] also exports them.

## What can be removed?

For a part `r` satisfying the standard formula `Q`, the following hold.

```text
supp Q = Q.body.names
r.1.dom ⊆ supp Q ⊆ supp r
supp r = supp Q ∪ r.1.rng
```

The range here is the set of **names stored as heap values**. Numerals
contribute no names. `formula_names`, `domain_support`,
`formula_support`, `payload_support` and `value_iff` justify computing
these tests from the syntax and heap. A name in an address, a token
or a required value cannot be removed while satisfying the same formula.
A pointer value admitted by `ptAny` can be removed if no other part
of the formula forces it.

The proof uses more than the two abstract laws. By induction on the
standard body, all its satisfying heaps have the same domain
(`domain_eq`). Moving an address outside formula support to a fresh atom
would preserve satisfaction but change this domain. Conversely, fixing
the names of a satisfying part fixes the body, including subformulas
inside its lock and handle tokens. The numerical level is unchanged.

In `permute`, (F) bounds token support by formula support. Equivariance
preserves satisfaction, and (V) lets the edited heap still join an
unchanged frame. In `replace w v r`, swap only if `r` contains `w`.
In that case `Admissible` requires `w ∉ supp Q` and `v ∉ supp r`.
A clean payload can already contain `v`. Swapping it too would
introduce `w`. `replace_val` gives the exact update at each address.
`replace_spec` preserves the entire token component and the heap
domain, including every share, held bit and handle. It implies the
sufficient direction of `removable_iff`.

## Many holdings, one stand-in

| API | Guarantee |
| --- | --- |
| `fresh_family`, `family` | One stand-in can avoid any extra finite set. The edited finite product omits `w`, has the same layout and still joins every old frame. The frame itself may contain either name. |
| `Holds`, `sources`, `stored_iff` | Count **slots** with a free or stopped payload containing `w`. A key or a held or running status by itself is no source. |
| `table`, `holds_table`, `patch` | Edit a finite set `K` of native slots. Retain keys, formulas and statuses. Under goodness and eligibility, apply [`Receipt.Patch.fits`][receipt] to preserve fit and the layout of the whole. |
| `sources_table`, `clear_iff` | The remaining sources are precisely `sources w T \ K`. Clearance means `¬ Stored w`, even if some other component knows `w`. |
| `clearable_iff` | Some clearing patch exists iff `sources w T ⊆ K` and `Flexible w T`. This quantifies over all patches from the receipt API, including changes other than swaps. |

### Live repair requires a route

`guards_eq` and `path_iff` show that a patch preserves the graph of
shares in free locks and the routes from a fitting frame of the same
layout. To use `repair_locks`, supply a supported pool and actor, a
reserved stand-in and an eligible finite set of **free locks**. For
each one give a `LockPath` from that actor in the *original* table.
By [`lockPath_iff`][guard], a starting share and a path through free
guards suffice.

The native unmarked editor opens guards, acquires the lock, writes and
releases, then restores the guards. The next route is still available
even if it passes through a previously edited lock. The return value
includes `Edits`, knowledge, fit and the original actor part. The
editor is a particular environment. The theorem gives no permission
to insert these moves into an arbitrary observer's script. Joining
a stopped thread consumes its handle, so stopped parts are included
in the static patch only.

## From a finite publication to a source receipt

In a [logged source history][receipt], `persists` keeps an exact
secret-bearing holding at the same slot unless an outside label gives
`w` to the outside or a selected actor takes it. This permits outside
deposits. In particular, `changed_took` needs no program order when
an old holding disappears and the outside receives no `w`.

For a *new* publication, use `publication_took`. Split the log into
two consecutive pieces at a cursor of your choice. Supply the following.

- The uniform run order `LeR`, a named fitting start, a permitted stop
  postcondition, persistent base actions and no invention. Reserve `w`
  in the scheduler and show the target's own starting pool is
  `Apart w`. The order supplies validity of both programs.
- `Flexible w T` at the initial table. Up to publication, no outside
  letter gives or deposits `w`.
- The final slot has formula `Q` and part `r` containing `w`. It is
  `Readable` from the final frame via a free-lock route or a directly
  owned thread handle. At the split cursor, this **exact** holding was
  absent. For an initially running thread, the start itself can be the
  split cursor.

If the final key initially held a copy of `w`, persistence without
receipt would keep that same holding at both cursors, contradicting
the gap. This handles reuse of a key even when the final payload
equals the initial one. Otherwise, edit exactly the initial source
slots. `fresh_reserve` avoids the finite union of names made on both
sides. `alternative` extends the scheduler reservation while leaving
the original log literal, and constructs a fitting, cleared second
start. It does not by itself transport any steps to that start.

Without a receipt, [`Logged.replay`][receipt] now transports the prefix
to the second start. `access` preserves the exempt final read, even
through edited guards. The [pool order][names] would require an earlier
supply in this test, contradicting clearance and the clean outside
history. The resulting `Turn.took` belongs to the original schedule,
possibly to a forked descendant. `Turn.received` places `w` in that
actor's part. The receiver need not be the publisher.

**Limits.** A continuously available cache is no publication witness.
For outside deposits, `alternate_took` accepts an explicitly cleared
second start, a layout-preserving frame map and the local
`Receipt.Outside` obligations for each earlier move. The publication
slot must be exempt. The construction does not discharge those
obligations on arbitrary dynamic histories. Nor does it eliminate
rigid formulas, supply missing shares, or choose one fresh atom for
an infinite run. It proves neither unrestricted (O) nor full Unif.

## Checked clients

The [mixed and nested examples][mixed] edit two real copies of name 4
at addresses 2 and 3. A partial edit leaves a copy. An exact-value
invariant or the address itself blocks removal. In the nested example
the editor owns only lock 6, whose payload contains the share of lock 1.
The client proves both edits take place and that editing just the guard
preserves access to the other copy.

The same client replays a receipt-free publisher at a fresh cleared
start. When comparing the valid cache lookup to itself, it instead
locates a real receipt before the write. The [lifetime example][life]
constructs a native acquire/release pair. The original payload is
restored, but the intermediate held cursor forces a receipt.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.RoundNames.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms'
for f in tests/ssa/RoundNames/Payload*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f" || exit 1
done
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RoundNames
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Silmaril.SSA.RoundNames.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

[laws]: ../ssa-v2/krishnaswami-tok-named.md
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#token-support-and-heap-renaming
[api]: ../../../Silmaril/SSA/RoundNames/PayloadSwap/Thms.lean
[defs]: ../../../Silmaril/SSA/RoundNames/PayloadSwap/Defs.lean
[receipt]: ssa-round-receipt.md
[names]: ssa-round-names.md
[guard]: ../../../Silmaril/SSA/RoundNames/Guard/Thms.lean
[mixed]: ../../../tests/ssa/RoundNames/Payload.lean
[life]: ../../../tests/ssa/RoundNames/PayloadLifetime.lean
