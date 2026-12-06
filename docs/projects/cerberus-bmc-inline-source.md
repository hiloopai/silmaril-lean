# Source registration of reader continuations

`TypedBranch.Continuation.Inline.reader` computes the two terminal
inline entries from the selected typed reader. `Chain.Producer.walkSourceInline`
feeds those entries to the existing guard and raw-order passes. It takes
scoped UID assignments, the child caches, a branch condition evaluation and
the below-run-depth-limit premise, but no supplied continuation bodies.

The reference is Cerberus
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).
[`inline_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L592-L631)
registers a save by substituting its defaults, and a run by looking up the
label in the original procedure, checking arity, and substituting the run
arguments. Both entries are keyed by the **occurrence UID**, not the saved
label. The inliner allocates and annotates the UIDs; the Lean slice does
not reproduce that allocator.

- `findLabel` models the supported procedure lookup, not a prepopulated
  label-to-expansion map. A left sequence match preserves the right
  context, whereas a right match does not preserve the left. Bound nodes
  are opaque, as in the pin. Case lookup is bounded and checks all arms
  before selecting the first match; this conservative check may reject
  an unsupported arm that the pin would not search. `seqAt` visits the
  actual administrative occurrences at effect-child paths.
- `bindArguments` checks arity and distinct formal keys before pairing.
  `substitute` admits the binder-free returned-symbol body and retains
  the reference's type and annotations while replacing its expression
  node, as in
  [`unsafe_substitute_pexpr`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_substitute.ml#L11-L20).
  This fragment rejects unbound returns rather than leaving them unchanged.
- `reader_registered` proves the exact entries on the parsed reader frame
  with linked label/formal keys, a source lookup miss in the branch prelude,
  and two distinct scoped UIDs. The run body contains the actual source
  conversion argument; the save body contains the actual fall-through
  default. `registered_expansions` proves that both passes resolve those
  bodies through `Scope.expansion`. No lookup result is an input to these
  two statements.

`BmcSSA.ssa_e` recursively rewrites and [updates those same inline map
keys](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1029-L1046).
[`z3_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L1885-L1892)
reads them; it does not replace these effect entries with SMT terms. For
correspondence to an actual run, the two keys still need to be attested as
correct for the expanded owner and referenced by the later passes without
aliasing; the actual updated entries must come from processing these
instantiated bodies. The pure effect constructor survives `inline_e` and
`ssa_e` when their pure-expression processing succeeds; the guard and
order passes neither evaluate the payload of `Epure` nor require equality
of the annotated payloads before and after SSA. No pure inlining, SSA
renaming, target conversion, SMT evaluation, or installed-script parity
is proved by this source registration.

The ranked reader's fallback cut now uses the actual registered expansion.
`Local.checkPureSave` derives an empty action/order cut from an `Esave`
whose expansion is pure. `checkUndefSave` further recognizes the
substituted `undef` and derives an unchanged taint environment with no
atoms or dependency candidates. Neither check uses expected replay
outputs. The older replay paths remain available for other shapes. The
synthetic-prefix test exercises the live registration and rejects a
missing expansion and insufficient fuel in both checks. The return
`Erun` and other reader cuts still have their own admissions.

The unchanged typed-source regression derives both substituted bodies and
feeds them to the guarded order pipeline. Only the administrative UID
assignments and child caches are synthetic, not the source expansions.
The test also rejects synthetic wrong-label and wrong-arity variants of a
working frame, and still checks the independent activity and raw-order
receipts. It is not a capture of the upstream inline map.
