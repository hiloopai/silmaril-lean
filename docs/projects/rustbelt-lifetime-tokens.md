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

The model's local death continuation is a premise on each alive entry. Given dead
borrow storage, a delayed borrow payload, and a death witness, it must return
the borrow storage, the delayed inheritance payload, and the complete count
fragment under `↑borN`. The frozen source continuation also takes and returns
the registry authority and the live strict subintersections. Its reborrow
continuation uses the full indexed slice fragment to restore a slot in a strict
subintersection, refill it with a delayed payload, and recover its unit count
ticket. That indexed transition and the corresponding cross-entry continuation
contract remain to be proved for the full source rule. The standalone invariant
also leaves registration phase selection independent of the atomic authority.
[Cross-entry contract][continuation] · [Indexed reborrow restoration][reborrow] ·
[Registration phase selection][phase]

## Remaining lifetime rules and adequacy

- Port the persistent inclusion rules and the token accessor for
  intersections with unequal fractions. [Inclusion and intersection signatures][inclusion]
- Use the pinned Iris `Boxes` and the registered borrow state to prove
  `bor_create`, indexed access, and `bor_acc_strong`. Its close wand must
  rebuild a borrow using the caller's replacement proposition and delayed
  obligation, and return the caller's fraction. [Borrow creation][borrow] ·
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
[reborrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L70-98
[phase]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/faking.v#L53-78
[inclusion]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L136-150
[borrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L70
[accessors]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L149-213
[boxes]: https://github.com/hiloopai/iris-lean/blob/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d/Iris/Iris/Instances/Lib/Boxes.lean
[rb1]: https://github.com/hiloopai/silmaril-lean/pull/5755
[adequacy]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/adequacy.v#L20-32
[soundness]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L63-70
