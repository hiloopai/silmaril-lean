# RustBelt POPL 2018 lifetime tokens

This RB-2 slice implements the atomic lifetime authority, fractional tokens for
multisets of atomic names, and persistent death witnesses in Iris. It follows
the [RustBelt paper, §5 and Figure 4][paper], the `popl18` artifact at
`eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`, and the repository's
`iris-lean` pin [`8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d`][iris].

## Checked declarations

The public Lean namespace is `Silmaril.Semantics.Rust.RustBelt.Lifetime`.
[Defs.lean][defs] uses positive atomic names, finite multisets, and disjoint
multiset union for lifetime intersection. Each occurrence contributes one
fractional fragment. The authoritative finite map sends live entries to the
left summand at fraction one, and dead entries to the right summand at unit.
One right-summand fragment at any constituent suffices for `lft_dead`.
The management invariant holds that authority. [Coq definitions][definitions]

| Lean declaration in [Thms.lean][thms] | Checked rule and source |
| --- | --- |
| `atomic_alloc_update`, `atomic_end_update` | The two authoritative-map updates in Coq `lft_create`. Allocation needs an unused key. Ending replaces the entry and consumes the full live fragment in the same frame-preserving update. [Allocation][alloc] · [Death update][end] |
| `atomic_ctx_init`, `atomic_ctx_persistent` | Allocate the empty authority and put it under the persistent management invariant. Iris Lean permits this allocation under any mask. The corresponding Coq `lft_init` also allocates the intersection authority. [Signature][init-sig] · [Coq proof][init] |
| `atomic_lft_create` | Under a mask containing `↑lftN`, allocate a fresh singleton in the management map and close the invariant. Return its full token and a boxed wand that consumes that token, steps from `↑lftN` through the empty mask, closes the invariant, and returns the dead witness under `↑lftN`. This is the atomic part of the source creation rule. [Signature][creation-sig] · [Coq proof][creation] |
| `lft_tok_fractional`, `lft_tok_as_fractional`, `lft_tok_timeless`, `lft_dead_timeless`, `lft_dead_persistent` | Split or combine tokens for the same lifetime by adding positive rational fractions. Tokens and dead witnesses are timeless, and dead witnesses can be reused. [Signature][instances] · [Coq fractional proof][fractional] |
| `lft_tok_sep`, `lft_dead_or`, `lft_tok_dead`, `lft_tok_static`, `lft_dead_static` | Combine or split equal-fraction tokens across an intersection. Death of either operand witnesses its death. Any live fraction conflicts with a dead witness for the same lifetime. The empty multiset has a token at every fraction and cannot be dead. [Signature][laws] · [Coq proofs][primitive] |

The model uses Iris Lean's `Csum`, positive fractions, finite-map
`Heap` lemmas, `Auth`, `iOwn`, and invariant accessors. In particular, the full
live fraction is exclusive at its key and the dead entry is its own core.

## Ordered intersection death

The intersection registry from [#5813][registry] keys the authority by multiset
equality. [#5851][entries] equips each key with its borrow box, count authority,
inheritance box, and local death continuation.

| Lean declaration in [Thms.lean][thms] | Checked rule and source |
| --- | --- |
| `intersection_kill_ordered` | Given the singleton dead witness, registry authority, and undelayed entries, return the same authority, dead entries for the kill set, and the original entry family over the disjoint complement. The update uses `↑borN ∪ ↑inhN`. [Ordered kill and affected set][pass] |
| `lifetime_end_singleton` | Given the atomic and intersection invariants and a full singleton token, update the atomic entry, take the single later step from `↑lftN` through `∅`, run the ordered pass, and close both invariants before returning the singleton dead witness. [Atomic ending and closure][end-pass] |

At each step the pass chooses a pending key of maximal multiset cardinality,
counting repetitions. Every registered strict supermultiset is selected by
upward closure and has strictly greater cardinality, so its entry is already
in the processed map. The pass takes the zero count authorities from those dead
entries, gives them to `lifetime_entry_kill`, and uses the returned authorities
to rebuild the processed entries. The killed entry joins that map only after
the transition has returned its dead storage and zero count. Entries supplied
in the dead phase retain that storage. The complement stays outside the pass.

## Indexed reborrow restoration

`indexed_borrow_own` pairs the persistent intersection agreement with a
fractional singleton fragment at the registered borrow name. The full
fragment for a stored slice is the source's `idx_bor_own`. A full fragment
for a reborrowed slice records its larger target. Agreement with the
authoritative map determines the exact slice and state and permits the
exclusive update. The proposition is tied to the same slice name by the
Iris box's persistent `slice` resource. [Ghost resources][indexed-definitions] ·
[Source reborrow][reborrow]

| Lean declaration in [Thms.lean][thms] | Checked rule and source |
| --- | --- |
| `indexed_borrow_insert` | Given registered live borrow storage and `▷ P`, allocate a fresh full slice with a stored fragment. The box aggregate becomes `P ∗ Pb`. [Live borrow allocation][borrow-insert] |
| `indexed_reborrow_open` | With the full stored fragment, its slice, and an actual unit ticket at the strict larger intersection, empty the smaller slot under a mask containing `↑borN`. Return `▷ P` and the full reborrowed fragment, and park the ticket in the smaller slot's accounting. [Open and park the ticket][reborrow-open] |
| `indexed_reborrow_restore` | With the full reborrowed fragment, its slice, and `▷ P`, change that slot to stored, refill the box, and extract the unit count ticket from the replaced accounting entry. Return the full stored fragment. [Restore the slot and recover the ticket][reborrow] |
| `indexed_reborrow_restore_registered` | At `↑borN`, use the indexed registry agreement to locate the smaller live entry, restore its slot, and return the original registry authority and updated live collection along with the stored fragment and unit ticket. [Registry access and restoration][reborrow] |
| `lifetime_entry_kill_reborrow` | Run one ordered cross-entry death step under `↑borN ∪ ↑inhN`. Registered strict supersets supply zero counts. Pack the full restored fragment with the remaining delayed payload for the predecessor death shift, combine its returned count fragment with the recovered unit, reset the larger count, and fill its inheritance box. The registry, zero counts, and live collection are returned. [One-entry death][kill] · [Predecessor shift and count][reborrow] |

The indexed rules use undelayed ownership of the live borrow storage and
preserve the single later on the payload. The cross-entry step assumes
coverage of registered strict supersets by the zero counts and of registered
strict subintersections by the supplied live collection. It also assumes
the larger box aggregate `P ∗ Pb`, the full reborrowed fragment, and a
predecessor `entry_death_shift` over those fixed registry maps. That shift
must yield the delayed inheritance payload and the previous count fragment.
[Cross-entry contract][continuation] · [Source ordering][pass]

## Recursive intersection death

The recursive model keeps both authorities under `mgmtN`. Its registry relates
each entry's phase to the same atomic map. `recursive_entry_alive` is a
well-founded Lean definition by proper submultiset inclusion, matching Coq's
`Fix_F` rather than requiring a guarded Iris proposition fixpoint. The
predecessor wand quantifies over the registry at the time it runs and owns the
live entries of all registered strict subintersections. It returns these
resources and the same registry authority, along with the dead borrow storage,
delayed inheritance payload and matching count fragment. The borrow and
inheritance payloads retain their source laters. [Recursive definitions][continuation]
· [Coq unfolding and non-expansiveness][unfolding]

| Lean declaration in [Thms.lean][thms] | Checked rule and source |
| --- | --- |
| `recursive_entry_alive_unfold`, `smaller_live_entries_filter` | Unfold the live entry at one key and identify the proof-indexed smaller-entry resource with the exact strict-subintersection submap. |
| `recursive_entry_alive_init`, `recursive_lifetime_ctx_init` | Allocate the empty live entry and its initial zero-count continuation, or initialize the combined invariant with empty authorities. [Entry resources][phase] · [Context initialization][init] |
| `recursive_death_shift_reborrow` | Extend a predecessor continuation for every registry. Use the indexed fragment to locate the smaller entry, restore its slot, return it to the live collection, pass the full stored fragment under a later to the predecessor, and add the recovered ticket to the predecessor's count fragment. [Source reborrow][reborrow] |
| `recursive_lifetime_entry_kill` | Source `lft_kill` at the resource level. Given a live entry, its death witness, live strict subintersections and processed strict supersets, apply the recursive continuation, reset the count and fill the inheritance box. The surrounding resources are returned. [One-entry rule][kill] |
| `recursive_intersection_kill_ordered` | Kill an upward-closed registered submap with a death witness per key. A maximal pending key gets its zero counts from processed supersets. Its live phase implies the live phase of every strict subintersection, and the order keeps those keys available. The pass threads their returned resources through the remaining entries, including keys outside the kill set. [Source pass][pass] |
| `recursive_lifetime_end_singleton`, `recursive_lifetime_create` | End a singleton through one later under the empty inner mask, run the pass under the borrow and inheritance namespaces while management is open, and close management at the new atomic phase. Fresh singleton creation returns a boxed wand for that ending rule. [Source creation and ending][creation] |

## Remaining lifetime rules and adequacy

- Port the persistent inclusion rules and the token accessor for
  intersections with unequal fractions. [Inclusion and intersection signatures][inclusion]
- Source registration (`ilft_create`) still needs atomic-authority phase
  selection for arbitrary intersections, including inserting a dead atomic
  constituent when one is absent, and allocating and registering the empty
  dead entry. Inheritance extension and extraction and the full
  `raw_bor_unnest` operation under the management invariant also remain.
  The recursive predecessor construction operates on the indexed resources
  furnished by the low-level rules. [Registration and faking][phase] ·
  [Source reborrow creation][reborrow-creation]
- The strong accessor needs lifetime inclusion, fraction-accounted indexed
  open and close, and a close wand. That wand consumes the caller's delayed
  replacement proposition and delayed empty-mask obligation from the
  replacement to the original payload under a death witness, then returns a
  borrow of the replacement and the original fraction. The checked
  restoration uses the same slice and payload and recovers a count ticket.
  [Strong accessor and close proof][accessors] · [Pinned Iris Boxes][boxes]
- RB-1's operational theorem takes Iris adequacy as a premise. The
  λRust heap interpretation and WP adequacy bridge, semantic typing rules
  including lifetime creation and ending, and closed type soundness still
  need proofs. [RB-1][rb1] · [Coq adequacy][adequacy] · [Coq closed soundness][soundness]

## Targeted build

```sh
lake build --wfail +Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms
scripts/check-layout.sh
```

[paper]: https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf
[iris]: https://github.com/hiloopai/iris-lean/tree/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d
[defs]: ../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean
[thms]: ../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Thms.lean
[definitions]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L12-92
[invariant]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L112-185
[alloc]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L109-127
[end]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L128-137
[init-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L154-158
[init]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L21-32
[creation-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L95-96
[creation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L109-179
[instances]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L62-83
[fractional]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L289-297
[laws]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L88-93
[primitive]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L266-288
[registry]: https://github.com/hiloopai/silmaril-lean/pull/5813
[entries]: https://github.com/hiloopai/silmaril-lean/pull/5851
[pass]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L58-107
[end-pass]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L128-178
[continuation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L135-162
[indexed-definitions]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L192-201
[kill]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/creation.v#L13-56
[reborrow-open]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L29-53
[reborrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L70-98
[phase]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/faking.v#L53-78
[inclusion]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L136-150
[borrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L70
[borrow-insert]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L25-47
[accessors]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L149-213
[boxes]: https://github.com/hiloopai/iris-lean/blob/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d/Iris/Iris/Instances/Lib/Boxes.lean
[rb1]: https://github.com/hiloopai/silmaril-lean/pull/5755
[adequacy]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/adequacy.v#L20-32
[soundness]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L63-70

[unfolding]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L230-301
[reborrow-creation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L11-69
