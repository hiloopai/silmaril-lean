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

## Strong borrow access

The public `bor_acc_strong` follows the non-atomic accessor used for the
lifetime logic of RustBelt §5 and the unique/shared reference typing in
Theorem 7.1. `bor` existentially selects an included lifetime and owns a
`raw_bor` there. A raw borrow owns a full stored slice fragment and a
persistent slice with the source's delayed boxed equivalence to its exposed
payload. [Paper][paper] · [Coq predicates][borrow-definitions] ·
[Coq signature][strong-sig] · [Lean statement][thms]

At the frozen revision, `model/accessors.v` has SHA-256
`0045e7e6825b252309f8b41f4367b2b693c8692e52c2bee5d19ad63e0056ef15` and
`model/definitions.v` has SHA-256
`4277efbcfed820087a4baed14f3b70e3f45be20bc2909676adaa8ee7b408d4e6`.
[Accessor proof][accessors-close] · [Model definitions][borrow-definitions]

For any caller mask `E` containing `↑lftN`, opening consumes the borrow and
the caller's `lft_tok γa q κ`. The inclusion accessor lends a fraction
`q'` at the registered lifetime `κ'`. The open transition checks the
registry and the borrow authority, empties the slice, and parks that token in
the `.opened q'` slot. It restores `E` and exposes the inclusion, `▷ P`,
and a close wand. [Inclusion accessor][inclusion-acc] · [Coq open][accessors-open]

For any replacement `Q`, the close wand consumes `▷ Q` and
`▷ (▷ Q -∗ lft_dead γa κ' ={∅}=∗ ▷ P)`. It reopens management, replaces
the empty slot with a filled slice for `Q`, and composes the empty-mask
obligation with the existing recursive death shift under `↑borN`. The box
aggregate and death shift change together, preserving the other slices and
the count and inheritance storage. Closing restores `E` and returns
`bor γa γ κ' Q` and the original `lft_tok γa q κ`. Management is open
only under `E ∖ ↑mgmtN`; the borrow namespace remains available there.
[Coq close][accessors-close] · [Pinned Iris Boxes][boxes]

## Ordinary access and shortening

| Lean declaration in [Thms.lean][thms] | Frozen source and contract |
| --- | --- |
| `lft_incl_dead`, `lft_incl_trans` | Transport death from the included lifetime to the caller's lifetime. Compose live-token loans in inclusion order and their recovery wands in reverse order. The death updates compose in reverse order as well. [Death transport][inclusion-dead] · [Transitivity][inclusion-trans] |
| `bor_shorten` | Given `κ ⊑ κ'` and `bor γa γ κ' P`, compose with the borrow's stored inclusion to its existential backing lifetime and reuse the raw slice there. This is an entailment on the existing resources. [Shortening signature][shorten-sig] · [Coq proof][shorten] |
| `bor_acc_cons` | Use `bor_acc_strong` and supply its delayed death obligation from the delayed empty-mask update `▷ (▷ Q ={∅}=∗ ▷ P)`. Shorten the returned borrow back to `κ`. [Derived accessor][derived-accessors] |
| `bor_acc` | Specialize `bor_acc_cons` to the identity update. At any `E` containing `↑lftN`, consume the borrow and `lft_tok γa q κ` to expose `▷ P`. The close wand consumes `▷ P` and returns the borrow of `P` at `κ` and the token at the exact same `q` and `κ`. Both updates start and end at `E`. [Ordinary accessor][derived-accessors] |

The frozen `lifetime.v` has SHA-256
`7f814e0f4580ddd7ba164d9a54eaebba71a6d2537bf898d30fee88db71f2e0d7` and
`lifetime_sig.v` has SHA-256
`2e324d03e5b173516d61d0e17361a10368d703321de559656e689de6c35ae809`.
The [fractional client][checks] imports `Thms.lean`, constructs `κ ⊑ κ ⊓ κ`
by splitting and recombining actual token fragments, and shortens a borrow at
`κ ⊓ κ` to `κ`. It frames one half of a full token, opens and closes twice
with the other half, and recombines them into the full token at `κ`.

## Reference typing seam

- `uniqOwnership κ own` interprets the source `ty_own` projection at a
  singleton location. The ordinary borrow owns full points-to for a value
  vector and the pointee's ownership for that same vector and thread.
  `lctx_lft_alive_local` splits the local context at the caller's fraction,
  loans a common fraction for the fresh component and all parents, and
  restores each context fragment when that exact loan returns. The full
  context agrees with the one used by the program judgments.
  [Unique type][unique-type] · [Local token loan][local-loan] · [Lean declarations][unique-thms]
- `write_uniq` proves the source's boxed `typed_write` contract at any
  pointee size given `OwnershipHasSize own size` and `LocalLifetimeAlive E L κ`.
  At a mask containing `↑lftN ∪ ↑lrustN`, it uses `bor_acc` to expose
  the length-correct old vector. The close wand takes a delayed replacement
  vector and its ownership, refills the registered borrow, and uses the
  original token fraction to restore the local context.
  [Source write][unique-access] · [Write judgment][source-write] · [Lean declarations][unique-thms]
- `read_uniq` proves the boxed `typed_read` contract for any pointee vector.
  The ownership projection uses the source `Copy.copy_persistent` field.
  At the caller mask, `bor_acc` exposes full points-to and a delayed copy
  of the pointee ownership. Its close wand takes back the original vector
  and points-to fraction and restores the borrow, pool token, and local
  context. [Source read][unique-access] · [Copy law][source-copy] ·
  [Read judgment][source-read] · [Lean declarations][unique-thms]
- `wp_eval_path` and `wp_hasty` run the frozen path evaluator at the caller
  mask, including chains of location offsets. `tctx_hasty_val'` converts
  between a hasty path entry and ownership at its evaluated value, so a
  returned borrow can be placed at the original path.
  [Source path evaluation][source-path] · [Lean declarations][context-thms]
- `tctx_extract_hasty_here_eq`, `tctx_extract_hasty_further`, and
  `tctx_extract_ctx_hasty` derive exact extraction at any list position.
  The semantic inclusion returns the local context at the original
  fraction and threads every residual entry, including blocked entries.
  `type_letpath` combines extraction and path evaluation with the
  substituted body. `type_let` and `type_seq` also apply to the unique
  read and write consumers. [Source extraction][source-extract] ·
  [Source path binding][source-letpath] · [Lean declarations][context-thms]
- `type_assign_uniq_extract` and `type_deref_uniq_extract` run the two
  non-atomic heap phases for one registered cell, using hasty paths as
  operands. The read binds one result. Both body rules return the original
  reference path before the residual entries. The checked offset client
  extracts a reference past two entries, writes, restores its order
  relative to an arbitrary frame, reads, and passes the frame, reference,
  and copied integer to a continuation using the original local context.
  [Source assignment][source-assign] · [Source dereference][source-deref] ·
  [Heap WP][lean-heap-wp] · [Typed client][unique-checks]
- `copy_tctx_incl` and `copy_elem_of_tctx_incl` derive an extra hasty
  entry from `Copy.copy_persistent`. Both entries refer to the same
  evaluated value and the remaining context stays in its original order.
  `tctx_extract_hasty_here_copy` checks the reflexive-subtype case of the
  source head rule. The checked `type_letpath` client extracts a Copy
  entry past an arbitrary frame and passes the resulting value to a
  continuation that requires the retained path, the frame, and the
  original local context.
  [Source Copy extraction][source-copy-extract] · [Checked client][context-checks]
- `OwnershipSubtype` projects the source `subtype` judgment to size and
  ownership. For every local fraction, that local context establishes a
  boxed entailment from the external context, with size equality and a
  boxed pointwise ownership wand. `subtype_tctx_incl` applies that wand
  at the selected entry's evaluated value and returns the same local
  context and fraction. `tctx_extract_hasty_here` consumes the source
  entry. `tctx_extract_hasty_here_copy_subtype` uses `Copy` on the source
  ownership to retain the original entry and convert its copy.
  `tctx_extract_hasty_frame` extends either rule past a prefix in order.
  [Source subtype][source-subtype] · [Source extraction][source-extract] ·
  [Lean declarations][context-thms]
- The checked `type_letpath` clients convert ownership of a fixed integer
  literal to ownership of any singleton integer and exercise both
  extraction rules. The Copy continuation receives the original entry
  at the literal ownership as well as the converted value. Full source
  subtyping also requires `□ ∀ κ tid l, ty₁.ty_shr κ tid l -∗ ty₂.ty_shr κ tid l`.
  The current semantic types expose ownership and lack those sharing
  projections. Executable block operations use the separate memcpy rules.
  [Checked client][context-checks] · [Source subtype][source-subtype] ·
  [Source memcpy][source-memcpy]
- `uniq_mono` uses `bor_shorten` for the ownership arm and `bor_iff` to
  change the pointee proof. The shared arm uses intersection monotonicity
  and `lft_incl_acc`. `shr_type_incl` uses `ty_shr_mono` on the shared
  projection. These semantic type proofs, the shared projection, and the
  fractured/shared accessor rules remain open. [Unique monotonicity][unique-mono] ·
  [Shared type and shortening][shared-mono]
- `tctx_borrow` uses `bor_create` to change a hasty owned pointer into a
  unique reference and a blocked owner at the same path. Freeability stays
  with the blocked owner, and `unblock_tctx_head` returns the original
  ownership after death while preserving the context tail. The clients
  check a typed write from a one-cell box and restoration after ending a
  fresh singleton lifetime. [Lean declarations][borrow-thms] ·
  [Clients][borrow-checks] · [Frozen rule][source-tctx-borrow]
- `tctx_reborrow_uniq` derives the shorter-to-longer inclusion from the
  lifetime contexts and calls `rebor`. It creates a hasty shorter reference
  and blocks the original longer reference at the same path. The blocked
  entry recovers the longer reference upon shorter-lifetime death.
  [Lean declaration][borrow-thms] · [Unique reborrow][unique-reborrow]
- `type_deref_uniq_uniq_instr` extracts and splits the borrowed vector
  using `bor_exists` and `bor_sep`. It rejects impossible payload shapes
  using `bor_persistent_tok`, opens the pointer cell using `bor_acc`, and
  uses the non-atomic load step to unnest the inner borrow. After closing
  the pointer cell and returning the token to the local context, the
  lifetime inclusion shortens the result from the intersection to the
  caller's lifetime. `type_deref_uniq_uniq` lifts the instruction into a
  `let` while preserving the extracted context tail.
  [Frozen nested dereference][source-nested-deref] · [Lean declarations][borrow-thms]

At the frozen revision, the checked unique-reference source files have these
SHA-256 hashes.

| File | SHA-256 |
| --- | --- |
| [`typing/uniq_bor.v`][unique-access] | `c38d5b37b6cea2ba9dba2a74affca46bb9c667d06e6c2540ab92d818cb84abea` |
| [`typing/borrow.v`][source-nested-deref] | `ccb48ed2fe9afdac94a34a0d52aaae0b821690ce32be3c69d82e3f5413e0f41f` |
| [`typing/lft_contexts.v`][local-loan] | `4ef1eeb3df38b8e9b7666a9117adc39a7521cdc16e3189491052ef2cf947de09` |
| [`typing/type.v`][source-copy] | `044011bd867cb15e58b7cbf2a2e24876e198858d70010ede2f2e4b0b4f800110` |
| [`typing/type_context.v`][source-path] | `6b460831ab51b183ab61862e9842276015ee5c2cb2927d5fe15336f57237158b` |
| [`typing/programs.v`][source-write] | `e777ceb80a277cd31ffbba8d9a1b5044ae54405a08c9a8e7c99717cfda60702b` |
| [`typing/int.v`][source-int] | `86977d35df74dd39495935e928ac1970f857a16e8ad795ddfbfa7748daf13571` |
| [`lang/notation.v`][source-notation] | `9ad36eb70c713d97a9f35b46439cc0e96cc76c9dc548050b00852a1abc6c8ed7` |

## Registration and borrow creation

`ilft_create` takes the atomic authority, registry authority, and delayed
entry family from the combined management invariant. An existing key yields
its registered names. A fresh key allocates empty borrow and inheritance
authorities and a zero count, then installs a live or dead entry according to
the atomic phase. If a constituent is absent, registration inserts one absent
atom as dead. Every previous phase witness remains valid because each uses an
existing atomic lookup. The result returns the authorities and delayed entry
family at the updated phase. `recursive_lifetime_register` closes management
and returns the persistent registration. [Frozen registration][ilft-create]
· [Phase test][registration-phase] · [Lean statements][thms]

`raw_bor_create` registers the lifetime before opening its entry. For a live
entry, it allocates a full borrow slice containing `▷ P` and an empty
inheritance slice with an exclusive extraction fragment. The recursive death
shift carries `P` from the borrow aggregate to the inheritance aggregate,
preserving the predecessor's resources and count. After death, the return
wand locates the same entry, consumes the fragment and removes the filled
inheritance slice to recover `▷ P`. For a dead entry, creation allocates an
empty borrow slice and keeps `▷ P` in the return wand. `bor_create` wraps
the raw borrow with reflexive lifetime inclusion. Both creation and recovery
restore the caller's mask `E` containing `↑lftN`.
[Frozen creation][raw-bor-create] · [Inheritance and framing][inh-frame]
· [Source signature][bor-create-sig]

| Frozen source file | SHA-256 |
| --- | --- |
| [`model/faking.v`][ilft-create] | `e998770690c7447e7568182bf95d30ca310e6514df337afa3b021e372d8d8e9f` |
| [`model/borrow.v`][raw-bor-create] | `d4135b7c9a639900bc4961abe2ccb630eb22c0fb732000e2a3db939299779442` |
| [`model/primitive.v`][inh-frame] | `0d3ec2d22a8b7d9ecb5e68ee937bbfa813cbc04ef3cee46952e799b0785caabe` |

## Reborrow and restoration

`rebor` takes the persistent inclusion of the shorter lifetime into the
original lifetime. It creates an index borrow backed by the shorter
lifetime and uses its inheritance receipt to recover the original index.
For a nonstatic shorter lifetime, the successor key is the multiset union
of the original backing key and the shorter lifetime. The union retains
repeated atoms. The inclusion rule combines independent fractional loans
into a common fraction and recovers both original fractions. At `static`,
the static token opens the index borrow directly.
[Frozen `rebor`][source-rebor] · [Indexed unnest cases][source-idx-unnest] ·
[Intersection loans][source-glb]

`raw_idx_bor_unnest` opens the registry and verifies both registered keys.
For a live successor, it removes the index slice and transfers the original
delayed payload from its predecessor into a new successor slice. The
predecessor is marked reborrowed and holds a unit count ticket. The
successor's death shift fills the predecessor slot, then passes the
recovered original index to the inheritance continuation. For a dead
successor, unnesting allocates an empty borrow slice. Both branches close
management at the caller's mask. [Registry update][source-raw-unnest] ·
[Resource transition and restoration][source-raw-transfer]

`raw_bor_shorten` reuses the raw borrow at an equal multiset key and uses
the transfer for proper submultiset inclusion. Ordinary `bor_shorten`
changes the inclusion to the existing backing key. `rebor` returns a
separate death-triggered recovery wand. [Raw shortening][source-raw-shorten] ·
[Ordinary shortening][shorten] · [Frozen `rebor`][source-rebor]

The lifetime client uses a shorter borrow, ends its extra constituent,
and reopens the recovered original. It also checks static access and
recovery from borrowing at an already-dead key. The CPS client reborrows
a unique reference made from a box, ends the extra lifetime, and recovers
the longer reference with its full token and the blocked box.
[Lifetime client][rebor-checks] · [CPS client][borrow-checks]

| Frozen reborrow source | SHA-256 |
| --- | --- |
| [`lifetime/lifetime.v`][source-rebor] | `7f814e0f4580ddd7ba164d9a54eaebba71a6d2537bf898d30fee88db71f2e0d7` |
| [`lifetime/model/reborrow.v`][source-raw-transfer] | `b852f30ef651c4a9cf0df8933f1043ee1b4330f7102ab4fc5dc491852bcb6997` |

## Nested ordinary borrows

`bor_unfold_idx` factors an ordinary borrow into a persistent indexed
descriptor and the full stored index fragment. `idx_bor_unnest` accepts an
outer borrow of that fragment at any backing key. A nonstatic outer
backing uses raw shortening and the checked transfer to the intersection
of the backing keys. Monotonicity combines the two persistent inclusions
from the public lifetimes to their backing keys. For a static outer
backing, the static token opens the index borrow and the left projection
shortens the inner borrow to the public intersection. The public
`rebor` proof uses this indexed rule with its original statement.
[Indexed signature][source-idx-sig] · [Backing cases][source-idx-unnest] ·
[Intersection monotonicity][source-intersect-mono]

`bor_unnest` fuses the source's existential selection and persistent
extraction into one registry update. For a live outer entry, it empties
and removes the outer slice, keeps the inner descriptor under a later,
and fills a new outer slice with the exclusive inner index. Its revised
death continuation reconstructs the original nested payload. It closes
management before taking one logical step under the same caller mask
`E`, then applies the indexed rule. For a dead outer entry, it reads
the authoritative death fragment, transports death to the public
lifetime, and allocates an empty borrow at the dead intersection. The
public-header clients cover distinct backing keys, a repeated atom in the
public intersection, static backing, and an already-dead outer lifetime.
[Ordinary rule][source-bor-unnest] · [Coq Iris pin][coq-iris-pin] ·
[Step mask notation][coq-step-mask] · [Clients][nested-checks]

## Splitting, combining, and existential extraction

`bor_sep` splits a borrow of `P ∗ Q` into borrows of `P` and `Q` at the
same public lifetime. Opening management locates the original full stored
fragment at its backing key. In the live phase, the proof empties and
deletes the old slice, splits its delayed payload, and fills two fresh
slices with the actual pieces. The death shift reconstructs the original
aggregate before passing it to the predecessor. In the dead phase, the
proof adds two empty slices to the dead entry. Both phases preserve the
original inclusion and restore the caller's mask `E`, which contains
`↑lftN`. The rule takes the borrow and lifetime context as its premises.
[Frozen split][source-bor-sep] · [Lean statements][thms]

`bor_combine` takes two ordinary borrows at one public lifetime and
returns a borrow of their separating conjunction. The proof shortens both
raw borrows to the intersection of their backing keys. In the live entry it
removes both filled slices and their full fragments, then stores the actual
delayed conjunction with a fresh fragment. The death shift reconstructs the
old aggregate so both original creation receipts can recover their payloads.
The dead entry supplies an empty slice. Both branches close management at
the original mask `E`, which contains `↑lftN`.
[Frozen combination][source-bor-combine] · [Lean statement][thms]

`bor_exists` turns a borrow of `∃ x, Φ x` into `∃ x, bor … (Φ x)` at the
same public lifetime. It chooses the witness from the delayed live payload
and fills a new slice with that instance. Death reconstruction packs the
instance back into the original existential. The dead phase uses the
source's inhabitedness premise to choose a witness and allocate an empty
slice. The proof uses the registered entry directly for both phases.
[Frozen existential rule][source-bor-exists]

The clients check simultaneous access to both split borrows using half
tokens, close them, end the lifetime with the recovered full token, and
retrieve the original conjunction from its creation receipt. They also
check live extraction and recovery of the original existential, and both
operations after death. The combining clients use live backing keys of
different sizes, open and close the conjunction with a half-token, and
recover both original payloads. A second client combines after the
lifetime has ended. [Lean clients][split-checks]

| Frozen source | SHA-256 |
| --- | --- |
| [`lifetime/model/borrow_sep.v`][source-bor-sep] | `afa37d1acfd20ae904f3a22305e4668906cd2b04466d9b116dc72030f1ba0fad` |
| [`lifetime/lifetime.v`][source-bor-exists] | `7f814e0f4580ddd7ba164d9a54eaebba71a6d2537bf898d30fee88db71f2e0d7` |

## Persistent access with a token

`bor_persistent_tok` uses the ordinary accessor to open a borrow of a
persistent proposition with the caller's fraction. It closes with a copy
of the delayed payload and retains the other copy, returning the original
fraction at mask `E`. A client reads with a half-token, ends the lifetime
with the recovered full token, and recovers the original payload through
the creation receipt. [Frozen accessor][source-bor-persistent-tok] ·
[Lean statement][thms] · [Lean client][checks]

## Token-free atomic access

`idx_bor_atomic_acc` takes the persistent indexed description and a
positive stored index fraction. The registered entry carries the phase
from the authoritative atomic map. In the live phase, management stays
open while the slice is empty. Closing translates the caller's payload
back to the stored proposition, fills the same slice, and returns the
same index fraction at the original mask. In the dead phase the
authority yields a persistent death fragment, which lifetime inclusion
transports to the public lifetime. The close returns the unchanged
index fraction without a payload. The live-token rule inverts this
disjunction using token/death incompatibility.
[Frozen indexed access][source-idx-atomic] · [Lean indexed access][indexed-access]

`at_bor_acc` removes both the atomic-storage namespace and the lifetime
namespace from the mask. A disjoint storage invariant lends its full
index until the indexed close. The lifetime-namespace branch reserves
half of its stored fraction, recloses its invariant, and opens management
using the other half. Both closing branches return the lent index to the
storage invariant and restore the caller's mask. The clients check live
access at the lifetime namespace and access after backing death at a
disjoint namespace with a smaller public lifetime.
[Frozen atomic access][source-at-atomic] · [Lean rules][atomic-access] ·
[Lean clients][atomic-checks]

| Frozen source | SHA-256 |
| --- | --- |
| [`lifetime/at_borrow.v`][source-at-atomic] | `87760a92f5accfb55e20b0db74b34c42023aee723910aa2f400b63c973c02f5f` |
| [`lifetime/model/accessors.v`][source-idx-atomic] | `0045e7e6825b252309f8b41f4367b2b693c8692e52c2bee5d19ad63e0056ef15` |

## Derived ordinary atomic access

`bor_acc_atomic_cons` closes the strong accessor with a replacement
and a delayed, empty-mask conversion from the replacement to the
original payload. It uses the original inclusion to return the
replacement at the caller's lifetime. The backing death shift runs the
conversion before invoking the original recovery continuation. Its
registry update replaces the exclusive slice and preserves the remaining
box aggregate. The dead branch restores the mask without a payload.
The client replaces `P` with `P ∗ Q`, reads the replacement and a neighbor
at the same backing key, and recovers both original payloads after death.
[Frozen replacement and same-payload access][source-derived-atomic] ·
[Lean declarations][atomic-access] · [Lean client][atomic-checks]

`bor_acc_atomic` uses the identity conversion for the same payload.
`bor_later` uses one logical step with `lftN` masked out, then stores the
payload with one fewer later. In the dead phase it closes and allocates
an empty borrow. `bor_persistent` requires a persistent payload, stores
one delayed copy on close, and returns the other or a death witness at
the caller's original mask.
[Frozen later rule][source-bor-later] · [Frozen persistent rule][source-bor-persistent]

| Frozen source | SHA-256 |
| --- | --- |
| [`lifetime/lifetime.v`][source-derived-atomic] | `7f814e0f4580ddd7ba164d9a54eaebba71a6d2537bf898d30fee88db71f2e0d7` |

## Token-free fracture

`bor_fracture` consumes an ordinary borrow of the full payload `φ 1`
and returns the persistent fractured borrow at the same public lifetime.
It allocates the full fractional ghost and opens the ordinary borrow with
`bor_acc_atomic_strong`. That accessor removes the live slice and closes
with a new filled slice at the backing key. The replacement carries an
empty-mask obligation to reconstruct the original payload at death.
The live fracture fills it with the full payload and ghost, then deposits
the stored index in the `lftN` invariant. Any complementary token would
contradict death, so the obligation recovers the full payload. The dead
branch closes the accessor and registers an empty slice at the dead public
lifetime before sharing it at `lftN`. Both paths restore the caller's mask.
[Frozen fracture][source-bor-fracture] · [Frozen replacement][source-ordinary-atomic] ·
[Frozen empty borrow][source-bor-fake] · [Lean rules][fracture-thms]

`frac_bor_atomic_acc` uses the same lifetime-namespace storage with
`at_bor_acc_lftN`. The live close reassembles the stored package and
restores the lent index. The dead result transports the backing death to
the public lifetime and closes without a payload. The clients exercise
both phases and use the existing fractional accessor to return a loan
before ending the lifetime and recovering the original creation receipt.
[Frozen accessor][source-frac-atomic] · [Lean clients][fracture-checks]

| Frozen source | SHA-256 |
| --- | --- |
| [`lifetime/frac_borrow.v`][source-bor-fracture] | `3a666623bdf8076e30c2b4666cdad5e3496d5c04022317f7c71be356f3130f07` |
| [`lifetime/model/faking.v`][source-bor-fake] | `e998770690c7447e7568182bf95d30ca310e6514df337afa3b021e372d8d8e9f` |

## Dereferencing a shared reference to a unique reference

The frozen `type_deref_shr_uniq_instr` consumes the hasty path for
`&shr{κ}(&uniq{κ'} ty)` and reads it with the non-atomic load. The result
is `&shr{κ} ty`. The external and local contexts entail aliveness of `κ`
and inclusion `κ ⊑ κ'`. The `let` form also uses a closed body and hasty
extraction, preserving the extracted context tail.
[Frozen instruction and let][source-shr-uniq-deref] · [Lean rules][shared-nested-thms]

`uniqShared` implements the shared arm of the unique reference with a
fractured pointer-cell loan and a delayed sharing accessor at `κ' ⊓ κ`.
`share_uniq` creates both from an ordinary borrow of the unique pointer's
payload. The sharing invariant at `shrN` retains either the exclusive
stored index or the initialized persistent sharing. Its first access
unnests the indexed borrow, spends one step outside `↑shrN`, and invokes
the pointee's sharing law. Later accesses close with the cached sharing.
[Frozen shared arm][source-uniq-shared-arm] · [Frozen delayed sharing][source-delay-sharing]

The dereference lends one half of the original lifetime fraction to the
pointer-cell accessor and transports the other to `κ' ⊓ κ`. The load
provides the step under the reduced sharing mask. The proof returns the
same points-to fraction and both token halves, restores the local context,
and shortens the shared result to `κ`. The non-atomic pool stays framed.
The typed integer client installs the sharing from an ordinary nested
unique input and performs the load with a singleton local context.
[Lean client][shared-nested-checks]

| Frozen source | SHA-256 |
| --- | --- |
| [`typing/borrow.v`][source-shr-uniq-deref] | `ccb48ed2fe9afdac94a34a0d52aaae0b821690ce32be3c69d82e3f5413e0f41f` |
| [`typing/uniq_bor.v`][source-uniq-shared-arm] | `c38d5b37b6cea2ba9dba2a74affca46bb9c667d06e6c2540ab92d818cb84abea` |
| [`typing/shr_bor.v`][source-shr-owned-arm] | `c8fc37ba42c25ec9b7827467b3e64830eb9fa85ebe7fbaac60b3c3f339df5074` |
| [`typing/util.v`][source-delay-sharing] | `d627144cbccd8651def54a8482d9f5ad952e9bcbd5174a9cf29390a085d6b65d` |

## Shared-reference subtyping

Frozen `shr_type_incl` derives
`type_incl (&shr{κ₁} ty₁) (&shr{κ₂} ty₂)` from `κ₂ ⊑ κ₁` and forward
pointee inclusion `type_incl ty₁ ty₂`. At a singleton location it applies
the source pointee's `ty_shr_mono` first and the boxed forward sharing
entailment at `κ₂` second. Each shared reference has size one. Its sharing
entailment preserves the fractured cell borrow and transforms the delayed
ownership of the same vector, as in the source's simple-type embedding.
[Frozen shared subtyping][source-shr-subtype] · [Frozen inclusion][source-type-incl] ·
[Lean rules][shared-subtype-thms]

`shr_mono` obtains both premises from the external context and the local
context at any fraction. The result is boxed and the entailment uses no
mask or live token. The model-local `PointeeSubtype` packages ownership and
sharing inclusion with explicit size indices. Its ownership projection
uses the existing `subtype_tctx_incl` at the full mask. A typed client
shortens a static shared reference to a fixed integer, widens the pointee
to the integer type, and performs the non-atomic read. It returns the
converted reference, integer, local context, and pool.
[Frozen contexts][source-lctx-incl] · [Frozen context coercion][source-subtype-tctx] ·
[Lean client][shared-subtype-checks]

| Frozen source | SHA-256 |
| --- | --- |
| [`typing/shr_bor.v`][source-shr-subtype] | `c8fc37ba42c25ec9b7827467b3e64830eb9fa85ebe7fbaac60b3c3f339df5074` |
| [`typing/type.v`][source-type-incl] | `044011bd867cb15e58b7cbf2a2e24876e198858d70010ede2f2e4b0b4f800110` |
| [`typing/lft_contexts.v`][source-lctx-incl] | `4ef1eeb3df38b8e9b7666a9117adc39a7521cdc16e3189491052ef2cf947de09` |
| [`typing/type_context.v`][source-subtype-tctx] | `6b460831ab51b183ab61862e9842276015ee5c2cb2927d5fe15336f57237158b` |

## Packed semantic types

`PackedType` is the subtype of the frozen product of discrete size,
pointwise ownership, and pointwise sharing. Its predicate checks
persistent sharing, ownership length, sharing with the exact token
at any mask containing `↑lftN`, and shortening from `κ` to `κ'`
given `κ' ⊑ κ`. `packPointee` uses these existing pointee fields
and the ownership-size proof. Packing and unpacking recover the same
data, and projection recovers the original `PointeeSharing`.
[Frozen type record][source-type-record] · [Frozen packing][source-type-pack] ·
[Lean packed API][packed-thms]

The packed OFE has the data's pointwise distance. Completion preserves
all four laws. The sharing law uses non-expansiveness of the borrowed
payload and the fancy update at the same mask. Size, ownership, and
sharing projections respect distance, and `type_incl` is persistent and
non-expansive in both arguments. The source's separate `TyWf` and
constructor contractiveness classes remain outside this packed record.
[Frozen laws at completion][source-type-cofe] · [Frozen inclusion][source-type-incl]

`type_incl_trans` composes `a → b → c` for size, ownership, and sharing.
`subtype_trans` reuses the same local context fraction and external
context for both premises. `shr_mono` uses the proved shortening and
covariance rule through the packed projection. The client widens a
literal through nonnegative integers to all integers, shortens a static
shared reference, and reads it with the local token loan.
[Frozen composition][source-type-incl-trans] · [Lean client][packed-checks]

## Guarded recursive packed types

`TyWf` carries a lifetime list and an external context alongside the packed
type. `ty_outlives_E_elctx_sat` uses the list-subpermutation premise and
local inclusion `α ⊑ β` to derive every `α ⊑ κ` requested by the metadata
from `β ⊑ κ` in the caller's external context. The fixpoint computes
metadata in the source's two passes, first projecting lifetimes and then
projecting the external context with those lifetimes.
[Frozen TyWf and outlives rule][source-type-wf] ·
[Frozen context satisfiability][source-external-sat] ·
[Frozen fixpoint][source-type-fixpoint]

`TypeContractive` uses the source's asymmetric distance, with size equal,
sharing at index `n` and ownership strictly below `n`. For `sharedRef κ`,
ownership delegates to the input's sharing at `κ`. Sharing places that
derived ownership under a later in an actual fractured borrow predicate.
Two iterations give an ordinary Iris contraction. The construction uses
`fixpointK 2` on the packed COFE with the frozen boolean seed, so the result
has all four packed laws. `fixpoint_unfold_eqtype` gives inclusion in both
directions at the same external and local contexts.
[Frozen type distance][source-type-dist2] ·
[Frozen shared constructor][source-shr-contractive] ·
[Frozen boolean][source-type-bool] · [Lean recursion API][packed-recursive]

The checked instance composes the frozen fixpoint and shared-reference
constructors. For `R = type_fixpoint (sharedRef κ)`, ownership of a singleton
location is `R.shared κ` there. The sharing equation contains `▷ R.own`
for the values in the lent cells. The type has size one, lifetime metadata
`[κ]` and external metadata `[(κ, κ)]`. A client unfolds the pointee
under another shared reference and shortens the outer lifetime with the
existing contextual covariance rule.
[Frozen unfolding inclusion][source-fixpoint-eqtype] · [Lean client][packed-recursive-checks]

`fixpoint_mono` compares the fixpoints of two `TypeContractive`
constructors. At the same external and local contexts, its pointwise
premise sends `a <: b` to `T₁ a <: T₂ b`. The Iris induction starts at
the target fixpoint by reflexivity and uses the reverse unfolding
inclusion to fold the target at each step.
`subtype_left_limit_preserving` closes the induction because the
subtype entailment at each caller fraction is non-expansive in the source.
The client compares recursive shared references at `static` and a
singleton lifetime using lifetime inclusion and pointee covariance.
[Frozen fixpoint monotonicity][source-fixpoint-mono] ·
[Lean theorem][packed-fixpoint-mono] · [Lean client][packed-fixpoint-mono-checks]

## Recursive Send and Sync

`Send` transports ownership of the same values between any two thread
indices. `Sync` transports sharing at the same lifetime and location.
The source uses non-atomic invariant pool names as thread indices. Each
judgment is an Iris entailment with no explicit lifetime-context, mask,
or pool premise.
[Frozen trait judgments][source-thread-traits]

`fixpoint_send` and `fixpoint_sync` require `TypeContractive T` and
preservation of the corresponding trait by `T`. Each uses the Boolean
seed and Iris fixed-point induction. Both sides of the thread-transport
entailments are non-expansive, so each trait is preserved by completion.
The simple-type `ty_of_st_sync` transports the value predicate under a
later while retaining the original vector and fractured borrow.
[Frozen induction][source-fixpoint-traits] ·
[Frozen simple-type transport][source-type-sync] · [Lean theorems][packed-recursive-traits]

For `R = type_fixpoint (sharedRef κ)`, the frozen `shr_send` consumes
the pointee's `Sync` evidence. Composing it with `ty_of_st_sync` gives
the `Sync` induction step. Unfolding `R` with the resulting `Sync R`
then gives `Send R`. The checked client transports both a reference's
ownership and an independent shared view between thread indices while
framing the receiver's pool.
[Frozen shared-reference transport][source-shr-send] · [Lean client][packed-recursive-trait-checks]

The frozen `spawn_type` also requires `TyWf` for the closure and result,
a typed `call_once`, and their outlives-static external context. The
frozen `arc_send` and `arc_sync` use both traits of the pointee. The
checked milestone supplies recursive trait evidence for such premises.
[Frozen spawn interface][source-spawn-type] · [Frozen Arc traits][source-arc-traits]

## Typed fork and child initialization

The CPS fork head step preserves the heap, returns poison to the
parent, and emits one child. `wp_fork_fupd` lifts that step and splits
the post-step resources between the child WP at the full mask and the
parent postcondition at its original mask.
[Frozen fork step][source-spawn-fork-step] ·
[Frozen fork WP][source-spawn-fork-wp] · [Lean WP][spawn-fork-wp]

`type_fork_instr` realizes the child-entry portion of `spawn_type` for
one Send-owned value and an independently typed child body. At the fork
step, `alloc_child_pool` allocates a full non-atomic pool and proves
its name differs from the parent's by full-pool disjointness. The child
receives that pool and the value at the child index, with the same
persistent external context and empty local and continuation contexts.
The parent recovers its original pool, local lifetimes, and residual
type context. `box_ownership_send` transports a box's delayed contents
while preserving its full cell vector and freeability.
[Frozen child entry][source-spawn-type] ·
[Frozen box ownership transport][source-spawn-own-send] · [Lean typing][spawn-typing]

The checked CPS client forks a child that deletes its boxed Boolean.
The parent continues through a real continuation call with a separate
boxed Boolean and its original local lifetime.
[Lean client][spawn-typing-checks]

## Child call_once and the finish continuation

`functionOwnership` extends the guarded function ownership to any fixed
arity. It records the actual recursive value and a boxed body contract
with boxed arguments and result. `type_call_iris_values` covers the
evaluated-value case of the frozen application rule with an empty
borrowed-lifetime list and empty caller local context. Its external
satisfiability premise is quantified over the fresh call lifetime.
The beta step exposes the body contract. The call allocates that
lifetime in the recursive registry and runs the checked `Endlft` rule
before passing the box, the same non-atomic pool, and the original
static token fraction to the result continuation.
[Frozen function ownership][source-spawn-function-own] ·
[Frozen application][source-spawn-call-iris] ·
[Frozen call syntax][source-spawn-call-syntax] · [Lean application][spawn-call-rule]

`wp_fork_call_once` uses that rule in the actual child, after allocating
its distinct pool. It transports the boxed environment to the child and
the boxed result to the parent index before the continuation applies
`finish` to the handle and result. The parent retains its pool and frame.
The checked Boolean identity closure returns its boxed environment to
that continuation, and the deletion client discharges the two-argument
result sink with the existing box-deletion rule.
[Frozen child and result handoff][source-spawn-type] ·
[Lean fork and handoff][spawn-call-handoff] · [Lean clients][spawn-call-checks]

## Finish publication

The frozen protocol uses the completion flag at `c` and result cell
at `c + 1`. The invariant has an unpublished state with flag `0`, a
published state with flag `1` and the result cell, result ownership,
and writer token, and a joined state holding both exclusive tokens.
`alloc_spawn_protocol` installs the unpublished state from the
initialized cells and full block freeability, allocating both tokens
and returning distinct finish and join handles. The join handle
retains freeability and the boxed result conversion.
[Frozen invariant and handles][source-spawn-invariant] ·
[Lean protocol][spawn-protocol-thms]

`wp_finish` executes the frozen two-argument closure. It evaluates
`c + 1` and writes the result with both phases of the non-atomic
store. For the single SC store to `c`, the proof opens the invariant
at the reduced mask and rejects the published and joined states by
writer-token exclusivity. It closes the published state with flag `1`,
the actual result cell, the supplied result predicate, and the writer
token. The postcondition restores the full mask, returns poison, and
frames the child pool.
[Frozen finish code][source-spawn-finish-code] · [Frozen finish WP][source-spawn-finish-wp]

`finish_result_publication` discharges the fork child's finish
contract at the parent-index box interpretation. The checked Boolean
client starts with initialized protocol cells, forks the checked
`call_once` closure, and publishes its boxed result. The parent
receives the protocol join handle and retains its pool and frame.
[Lean client][spawn-protocol-checks]

## Consuming join

`wp_join` proves the frozen CPS polling loop with the actual join
handle. Each iteration takes the recursive beta step and opens the
same invariant for the SC load. A zero poll restores the unpublished
state and retains the join token for the Löb hypothesis. A one poll
uses the load step to obtain the delayed payload, moves both exclusive
tokens into the joined state, and restores the full mask before the
non-atomic data read. The join token excludes a previously joined
state. The successful arm frees exactly the two protocol cells and
returns the loaded value through the handle's boxed result conversion.
[Frozen join code][source-spawn-join-code] ·
[Frozen join WP][source-spawn-join-wp] · [Lean join WP][spawn-join-thms]

The composed client runs the checked boxed-Boolean fork and finish,
joins with the resulting handle, and calls the parent's continuation
with the box at the parent index, the original pool, and the original
local lifetime context. The caller's frame is preserved through the
continuation. The result is a safety and partial-correctness theorem.
[Lean client][spawn-join-checks]

## Allocating spawn and boxed join

`wp_spawn` runs the actual language-level `spawn` closure. It allocates
two cells, initializes the flag to zero with the non-atomic store, creates
the protocol handles, and forks the application of the supplied child
closure to the new protocol address. The parent returns the address with
the exclusive join handle. The child receives the corresponding finish
handle and the result cell.
[Frozen spawn code][source-spawn-language-code] · [Frozen spawn WP][source-spawn-language-spec] ·
[Lean spawn WP][spawn-box-thms]

`joinHandleType` packs the frozen singleton owning arm, trivial sharing
arm, and pointee lifetime metadata. The ownership arm stores the
protocol handle with a parent-index boxed result predicate.
`wp_spawn_box` runs the wrapper's `new [#1]` and stores the linear join
handle in the fresh box. `wp_join_box` moves it out with the wrapper's
non-atomic read, consumes the inner two-cell block through `wp_join`,
deletes the outer one-cell box, and jumps to the caller's continuation
with the boxed result. The original pool and local lifetime context
are passed through both wrappers.
[Frozen handle type][source-spawn-handle-type] · [Frozen library wrappers][source-spawn-library-wrappers] ·
[Frozen letalloc][source-spawn-letalloc] · [Lean wrappers][spawn-box-thms]

The checked Boolean client starts from its boxed environment, with the
caller's pool, lifetime contexts, continuation, and frame. The child
closure calls `call_once` using the allocated address, with a fresh
non-atomic pool, and publishes through the checked `finish`. The parent
runs the boxed join wrapper on the returned handle and receives the
result at its original index. This is a safety and partial-correctness
proof for the composed CPS program.
[Lean end-to-end client][spawn-box-checks]

## Polymorphic boxed join typing

`join_type (ty : PackedType GF) (wf : TyWf ty)` proves
`TypedVal joinBoxFn (joinFunctionType ty wf).own` for the frozen
`fn(∅; join_handle ty) → ty`. Its external field at the fresh lifetime
`κ` concatenates the handle's well-formedness and outlives entries with
the corresponding result entries. The handle inherits both metadata
fields from `ty`. Join requires only `TyWf ty` at the type level. The
function value has a guarded body contract and the frozen size-one
simple-type sharing interpretation.
[Frozen join typing][source-join-type] · [Frozen function signature][source-spawn-function-own] ·
[Frozen unary notation][source-join-fn-notation] · [Lean join typing][spawn-typed-join]

`wp_join_box_body` runs the substituted body with the box ownership
still delayed. Its first read pays for the delayed exclusive handle and
box freeability. The typed body consumes its boxed argument and passes
the same pool and the local context required by the continuation along
with the boxed result. The shared-integer client uses the typed value
in a CPS call with a fresh lifetime. It derives both implicit outlives
entries and supplies the original local context and static fraction to
its result continuation, which is quantified over the receiving pool
index by the existing application rule.
[Lean body WP][spawn-box-thms] · [Lean shared-integer client][spawn-typed-join-checks]

`spawn_call_once_external_sat` derives the child call's external
requirements from the actual parent spawn signature at any parent and
child call lifetimes. It preserves the two well-formedness lists and
transports the two static outlives lists along the child lifetime's
inclusion in `static`.
[Frozen spawn typing][source-spawn-type] · [Lean child context][spawn-call-handoff]

## Polymorphic spawn typing

`spawn_type` takes packed environment and result types with their `TyWf`
and `Send` witnesses, and a `TypedVal` worker of type
`fn(∅; fty) → retty`. It proves `TypedVal` for the actual
`spawnLibraryFn worker` at `fn(E; fty) → join_handle retty`.
The declared `E` is the environment's outlives-static list followed
by the result's. The elaborated context adds the usual `FP_wf` entries,
using the result metadata for `join_handle retty`.
[Frozen spawn signature and proof][source-spawn-type] · [Frozen Send][source-spawn-send] ·
[Lean spawn typing][spawn-typed-spawn]

The worker evaluates the original `letcall` in a fresh child pool
using `spawn_call_once_external_sat`. The environment's `Send` witness
moves its boxed ownership to that pool's index. The result's `Send`
witness moves the returned box back to the parent index, where
`finish_result_publication` stores it. The parent allocates the
one-cell handle box, writes the exclusive handle, and jumps directly to
its return continuation with the same pool and local lifetime context.
[Frozen CPS call][source-spawn-call-syntax] · [Lean publication][spawn-protocol-thms] ·
[Lean wrapper WP][spawn-typed-spawn]

`spawn_type_integer_join` starts with a boxed integer environment and
uses both typed library values in actual CPS calls. It passes the
returned handle box to join and both calls end their own fresh lifetime.
The client passes the original local context and static fraction
to the result continuation. The WP gives safety and partial correctness.
[Lean typed integer client][spawn-typed-spawn-checks]

## Calls that borrow the caller's lifetimes

`type_call` implements the frozen call rule. It copies the function's
persistent ownership, extracts the argument context, and keeps the
residual context for the caller's continuation. Function and argument
paths run in CPS evaluation order using `wp_hasty`, including the
offset paths represented by `evalPath`.
[Frozen `type_call` and `type_call'`][source-type-call] · [Lean call rules][borrowed-call-thms]

The call lends a token on the intersection of the caller's local
lifetime list. The retained local context and the intersection token
may have independent positive fractions. The call registers the token
as a borrow under its new lifetime, fractures that borrow, and applies
`frac_bor_lft_incl` to derive the fresh lifetime's inclusion in every
lent lifetime. The list loan's close restores the original caller
fraction after the call's real `Endlft` step recovers the token. The
original pool, boxed result, and residual type context pass through
the caller's continuation inclusion.
[Frozen list loan][source-call-list-loan] · [Frozen fractional inclusion][source-frac-lft-incl] ·
[Frozen Iris call][source-spawn-call-iris] · [Lean call rules][borrowed-call-thms]

`type_call_two_lifetimes_then_end` calls a represented unary function
whose external context requires both call-to-caller inclusions. The
client evaluates an offset argument and ends both original local
lifetimes after the call using their recovered full context.
[Lean client][borrowed-call-checks]

## Binding a call result

`type_letcall` composes the frozen nonrecursive continuation rule
`type_cont_norec` with `type_call`. The outer CPS beta step binds
`_k` in the call expression. The function and argument paths are
closed, so that substitution affects only the return wrapper.
The actual return-side `Endlft` closes the borrowed call lifetime and
restores the caller's local context before entering `_k`.
[Frozen `type_letcall`][source-type-letcall] ·
[Frozen `type_cont_norec`][source-cont-norec] · [Lean rule][letcall-thms]

The rule takes the substituted body under the original continuation
context for every returned value. That premise proves the new
continuation contract, which receives the boxed result before the
residual type context. The checked client evaluates an offset argument
while lending two lifetimes, deletes the returned box, ends both caller
lifetimes with the recovered context, and jumps with the original frame
and pool.
[Lean client][letcall-checks]

## Closed spawn and join at Theorem 7.2

`closedSpawnJoinMain` allocates and initializes the worker's integer
environment, binds the result of the typed spawn, then binds the result
of the typed join. Both `letcall`s borrow the main lifetime and restore
its full local context before the next body. The worker returns its
owned integer box. Join consumes the protocol block and handle box.
The main body deletes the returned integer box and returns a zero-size
box of unit through the entry continuation.
[Frozen spawn and join types][source-spawn-library-wrappers] ·
[Frozen `type_letcall`][source-type-letcall] · [Lean closed main][closed-spawn-join-thms]

`closed_spawn_join_main_typed` derives `TypedVal closedSpawnJoinMain mainType`
using the checked integer worker type and the library value rules.
`closed_spawn_join_main_sound` applies the existing general semantic
soundness theorem with a local bundle containing `typeSigma` and the
exclusive-token functor of the frozen `spawnΣ`. Its only premise is
reachability from the actual entry call on the empty heap. It gives
nonracing and nonstuck for every reachable configuration. A checked
execution prefix reaches the spawn call with 37 in the allocated
environment cell after both phases of the non-atomic write.
[Frozen soundness][soundness] · [Frozen spawn functor][source-spawn-token] ·
[Lean closed soundness][closed-spawn-join-thms] · [Lean prefix][closed-spawn-join-checks]

## Remaining lifetime rules and adequacy

- The source's recursive `Copy` instance remains open. Its limit step
  must preserve both persistent ownership and shared access with the
  layout-dependent masks, pool, and lifetime token.
  [Frozen Copy record][source-recursive-copy-judgment] · [Frozen Copy induction][source-fixpoint-traits]
- The CPS model has a WP adequacy bridge and closed soundness from semantic
  typing of `main`. Semantic typing proofs for the remaining language rules,
  including lifetime creation and ending, are needed to cover the source
  type system. [Lean adequacy][lean-adequacy] · [Lean soundness][lean-soundness] ·
  [Coq closed soundness][soundness]

## Targeted build

```sh
lake build --wfail +Silmaril.Semantics.Rust.RustBelt.Lifetime.Checks \
  +Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Checks \
  +Silmaril.Semantics.Rust.RustBelt.Lifetime.SplittingChecks \
  +Silmaril.Semantics.Rust.RustBelt.Lifetime.NestedChecks \
  +Silmaril.Semantics.Rust.RustBelt.Lifetime.ReborChecks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Join.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.ClosedMain.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Checks \
  +Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Checks
scripts/check-layout.sh
```

[paper]: https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf
[iris]: https://github.com/hiloopai/iris-lean/tree/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d
[defs]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Defs.lean
[thms]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Thms.lean
[checks]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/Checks.lean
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
[ilft-create]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/faking.v#L12-79
[registration-phase]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L173-196
[raw-bor-create]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L13-76
[inh-frame]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L434-490
[bor-create-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L97-98
[inclusion]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L136-150
[borrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L70
[borrow-insert]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow.v#L25-47
[borrow-definitions]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L187-201
[inclusion-acc]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L308-316
[inclusion-dead]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L318-322
[inclusion-trans]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L343-352
[borrow-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L95-133
[strong-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L125-128
[accessors-open]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L13-34
[accessors-close]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L149-213
[boxes]: https://github.com/hiloopai/iris-lean/blob/8b7e85ded4d5a9c560c042362cefdc2f1fb6d18d/Iris/Iris/Instances/Lib/Boxes.lean
[shorten-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L102-104
[shorten]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L415-419
[derived-accessors]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L55-74
[reference-typing]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L15-195
[source-tctx-borrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L15-24
[source-nested-deref]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L142-172
[source-shr-uniq-deref]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L174-203
[source-uniq-shared-arm]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L11-32
[source-shr-owned-arm]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L10-17
[source-delay-sharing]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/util.v#L50-71
[shared-nested-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Nested/Thms.lean
[shared-nested-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Nested/Checks.lean
[source-shr-subtype]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L22-39
[source-type-incl]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L523-532
[source-type-record]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L22-48
[source-type-pack]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L154-208
[source-type-cofe]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L210-222
[source-type-incl-trans]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L542-573
[packed-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Thms.lean
[packed-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Checks.lean
[packed-recursive]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Thms.lean
[packed-recursive-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Checks.lean
[source-type-wf]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L56-74
[source-external-sat]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L273-288
[source-type-dist2]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L269-373
[source-type-fixpoint]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L6-38
[source-fixpoint-eqtype]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L92-97
[source-fixpoint-mono]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L100-115
[packed-fixpoint-mono]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Monotone/Thms.lean
[packed-fixpoint-mono-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Monotone/Checks.lean
[packed-recursive-traits]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Traits/Thms.lean
[packed-recursive-trait-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/PackedType/Recursive/Traits/Checks.lean
[source-recursive-copy-judgment]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L386-402
[source-thread-traits]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L411-423
[source-fixpoint-traits]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L45-90
[source-type-sync]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L503-520
[source-shr-send]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L47-58
[source-spawn-type]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/spawn.v#L84-109
[source-spawn-fork-step]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L350-351
[source-spawn-fork-wp]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lifting.v#L79-85
[source-spawn-own-send]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L131-137
[spawn-fork-wp]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Operational/Iris/Fork/Thms.lean
[spawn-typing]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Thms.lean
[spawn-typing-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Checks.lean
[source-spawn-function-own]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L11-48
[source-spawn-call-iris]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L245-322
[source-type-call]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L324-362
[source-type-letcall]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L364-397
[source-cont-norec]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L45-59
[letcall-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Function/LetCall/Thms.lean
[letcall-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Function/LetCall/Checks.lean
[source-call-list-loan]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L181-219
[source-frac-lft-incl]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L137-148
[borrowed-call-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Function/Borrowed/Thms.lean
[borrowed-call-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Function/Borrowed/Checks.lean
[source-spawn-call-syntax]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/notation.v#L90-94
[spawn-call-rule]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Function/Thms.lean
[spawn-call-handoff]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/CallOnce/Thms.lean
[spawn-call-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/CallOnce/Checks.lean
[source-spawn-invariant]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L30-51
[source-spawn-token]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L30-35
[source-spawn-finish-code]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L15-19
[source-spawn-finish-wp]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L83-95
[spawn-protocol-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Protocol/Thms.lean
[spawn-protocol-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Protocol/Checks.lean
[source-spawn-join-code]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L20-28
[source-spawn-join-wp]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L97-116
[source-spawn-library-wrappers]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/spawn.v#L75-145
[source-spawn-type]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/spawn.v#L75-114
[source-spawn-send]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L411-413
[source-join-type]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/spawn.v#L116-138
[source-join-fn-notation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L139-142
[source-spawn-handle-type]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/spawn.v#L13-29
[source-spawn-language-code]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L9-14
[source-spawn-language-spec]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/spawn.v#L64-81
[source-spawn-letalloc]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/new_delete.v#L43-46
[spawn-box-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Boxed/Thms.lean
[spawn-box-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Boxed/Checks.lean
[spawn-typed-join]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/TypedJoin/Thms.lean
[spawn-typed-join-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/TypedJoin/Checks.lean
[spawn-typed-spawn]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/TypedSpawn/Thms.lean
[spawn-typed-spawn-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/TypedSpawn/Checks.lean
[closed-spawn-join-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/ClosedMain/Thms.lean
[closed-spawn-join-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/ClosedMain/Checks.lean
[spawn-join-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Join/Thms.lean
[spawn-join-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Spawn/Join/Checks.lean
[source-arc-traits]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/arc.v#L201-216
[source-shr-contractive]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L10-54
[source-type-bool]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/bool.v#L10-19
[source-lctx-incl]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L86-90
[source-subtype-tctx]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L217-223
[shared-subtype-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Subtype/Thms.lean
[shared-subtype-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Subtype/Checks.lean
[source-rebor]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L156-167
[source-bor-unnest]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L169-180
[source-bor-sep]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow_sep.v#L13-73
[source-bor-combine]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/borrow_sep.v#L75-140
[source-bor-exists]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L76-85
[source-bor-persistent-tok]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L132-139
[source-idx-atomic]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L111-145
[source-at-atomic]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v#L48-63
[indexed-access]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/IndexedAccess.lean
[atomic-access]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/AtomicBorrow/Thms.lean
[atomic-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/AtomicBorrow/Checks.lean
[source-derived-atomic]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L29-53
[source-bor-later]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L102-111
[source-bor-persistent]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime.v#L122-130
[source-bor-fracture]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L39-54
[source-frac-atomic]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L56-67
[source-ordinary-atomic]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L215-264
[source-bor-fake]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/faking.v#L95-118
[fracture-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Fracture/Thms.lean
[fracture-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Shared/Fracture/Checks.lean
[split-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/SplittingChecks.lean
[source-raw-transfer]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L16-99
[source-raw-unnest]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L101-146
[source-raw-shorten]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L148-159
[source-idx-unnest]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L161-182
[source-idx-sig]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/lifetime_sig.v#L110-116
[source-intersect-mono]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L376-382
[coq-iris-pin]: https://gitlab.mpi-sws.org/iris/opam/-/blob/0e130281f7369e967cad2099d6a75210b1705d83/packages/coq-iris/coq-iris.dev.2017-11-14.0/url
[coq-step-mask]: https://gitlab.mpi-sws.org/iris/iris/-/blob/24ea529ae1482999ee248292c263049f5ce74711/theories/base_logic/lib/fancy_updates.v#L231-242
[nested-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/NestedChecks.lean
[source-glb]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L354-374
[rebor-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/Lifetime/ReborChecks.lean
[borrow-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Borrow/Thms.lean
[borrow-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Borrow/Checks.lean
[unique-type]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L11-22
[unique-mono]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L48-67
[unique-reborrow]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L112-121
[unique-access]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L132-158
[shared-mono]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L10-28
[local-loan]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L183-185
[unique-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Unique/Thms.lean
[unique-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Unique/Checks.lean
[source-write]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L58-64
[source-assign]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L192-216
[source-read]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L71-78
[context-thms]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Context/Thms.lean
[source-path]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L25-106
[source-extract]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L225-271
[source-subtype]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L523-532
[source-copy-extract]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L204-240
[context-checks]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Context/Checks.lean
[source-letpath]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L177-190
[source-copy]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402
[source-deref]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-242
[source-memcpy]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-292
[source-int]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L9-16
[source-notation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/notation.v#L44-46
[lean-heap-wp]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Operational/Iris/Lifting/Thms.lean
[lean-adequacy]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Operational/Iris/Adequacy/Thms.lean
[lean-soundness]: ../../../Silmaril/Semantics/Rust/RustBelt/CPS/Typing/Thms.lean
[soundness]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L63-70

[unfolding]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L230-301
[reborrow-creation]: https://gitlab.mpi-sws.org/iris/lambda-rust/-/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/reborrow.v#L11-69
