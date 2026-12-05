# Comparing x86 function bodies

Use the shared `Decompile.Region` for static views. A `Region` gives bytes
and a base address. `PureLeaf.FunctionObject.entryRegion` takes the suffix at
the entry offset, and `SqliteGetters.Body.entryRegion` takes the whole
getter symbol. Keep the original object or receipt when validating ABI,
relocations, symbol identity or executable mapping. A `LeafBundle.Body sig`
is a typed translation proposal, and its receipt's `Slice.functionObject`
supplies the concrete object for register validation.
[Body definitions](../../Silmaril/X86/Body/Defs.lean) ·
[LeafBundle definitions](../../Silmaril/Elf/LeafBundle/Defs.lean)

| Comparison | Evidence |
| --- | --- |
| Byte equality | Equal `Region.bytes`, irrespective of base |
| Placed extent equality | Equal `Region` values, including the base |
| Origin-normalized syntax | `SharesView relativeListing a b`, with both full Ext decodes successful |
| Canonical i32 syntax | `SharesView (canonicalView args) f g`, with both validators yielding the same expression |
| Observational equivalence | Equal projected outcome contracts on the same admitted scenarios |

`relativeListing` starts at zero and retains instruction sizes, offsets and
encoded operands. Relative displacements keep their original values.
`bytes_eq_of_relativeListing` recovers byte equality because Ext checks the
canonical re-encoding. The listing supports static comparison at distinct
origins. Its addresses and operands still require mapping and resolution
evidence for an execution claim. An assembler can emit bytes and a decoded
view independently, then test the emitted bytes through this existing
decoder. To run the canonical validator, supply a `FunctionObject` with its
normal validation metadata.
[Ext listings](../../Silmaril/X86/Decompile/Region.lean)

## Two orders at fixed types

The equivalence lattice is `Setoid A` ordered by inclusion on a fixed
carrier of bodies. A total view gives `Setoid.ker view`. For a partial view
use `viewEquiv` on the subtype with successful view evidence and
`viewEquiv_iff` to recover the shared witness. When comparing several views
in the same lattice, choose a common carrier on which the relevant views
succeed. The meet intersects equivalences (`Setoid.inf_iff_and`). The join
is the equivalence closure of their union (`Setoid.sup_eq_eqvGen`).
`sup_sound` combines sound equivalences into a sound join below the kernel
of the same interpretation. The raw union can miss a pair related through
a common intermediate body.
[Setoid API](../../Silmaril/X86/Body/Thms.lean) ·
[Checked union counterexample](../../Silmaril/Semantics/RelationSandwich/Checks.lean)

The contract lattice is `Input → Set Obs`. At each input the meet
intersects allowed outcomes and the join takes their union. Fewer allowed
outcomes give a stronger contract. Input admission is a separate choice:
use an admitted subtype as `Input`. `Contract.transport` reindexes
inclusion along a supplied map, for example from a smaller domain to a
larger one. Comparing contracts on a larger domain requires premises there.
`Contract.project_mono` takes direct images on the two sides, and
`contract_project` identifies this with composing observation functions.

`Contract.refinement left right` compares endpoint pairs with left
outcomes included in right outcomes. Read the left as the implementation
and the right as its allowed spec. `Contract.refinement_comp_le` composes
left-to-middle and middle-to-right using one intermediate endpoint, the
same scenario and the same intermediate contract. For different
intermediate interpretations or profiles, supply the premise propagation
and intermediate inclusion to `TranslationCeiling.observation_comp_le`.
`RelationSandwich` can store positive checker evidence as a lower bound;
a rejection needs independent semantic evidence to justify exclusion by
an upper bound.
[Translation ceiling composition](../../Silmaril/Semantics/TranslationCeiling/Thms.lean) ·
[Relation sandwiches](module-translation.md#relation-sandwiches)

## Applying a checker to a machine call

1. Use `checkView_iff` to turn kernel reduction of `checkView` into a
   shared-success witness. Two failed decodes or validations produce no
   witness, even when they fail identically.  The `body_eq_check` tactic
   closes a `SharesView view f g` goal in one step (see below).
2. For `canonicalView`, use `canonical_sound` to compare the projected
   outcomes. Supply an `Entry` for each body at each admitted scenario.
   Each entry carries its executable mapping, entry RIP and readable SysV
   return slot. The theorem uses equality of the six projected low-word
   integer input positions. For a separate value agreement proof or an
   existing receipt theorem, use `Canonical.Correct.refine` as needed,
   then apply `canonical_contract` with the input interpretation and
   its domain proof.
3. Use contract inclusion to consume the resulting observations, and
   compose or reindex with the laws above.
4. When the instruction set is not in `Ext.Instr` (e.g. BSR belongs to
   `Ext9.New`), `Ext.decode` returns `none`, so both `relativeListing` and
   `canonicalView` fail.  Use a direct byte view
   (`checkView (fun f => some f.entryRegion.bytes)`) for the strongest
   available syntactic check; `body_eq_check` closes the `SharesView` goal.
   `bytes_eq_of_relativeListing` and `canonical_sound` are unavailable;
   use independent per-body correctness certificates instead.

The semantic profile is the sequential `Ext` machine, with a designated
return address per entry and UD2 treated as a trap. The observation set
includes finite returns, traps, faults and actual infinite retirement
paths. Progress makes it nonempty for each admitted entry
(`Entry.observations_nonempty`). Termination comes from a finite return
witness, with machine determinism excluding all alternate outcomes
(`Entry.observations_of_firstReturn`). `observeResult` keeps the outcome
tag and fault reason, projects a returned state to low RAX and projects a
trapped state to unit.

The GCC and Clang SQLite 3.54.1 `sqlite3_setlk_timeout` receipts have
distinct bytes and relative listings. Both yield the same canonical
expression. `timeout_equiv` compares the singleton i32 return outcomes on
matched entries. Each separate `Canonical.Correct` theorem proves a first
return with one eight-byte stack read and an ABI frame. A paired comparison
of final states, instruction counts or exact traces needs its own
observation and proof, including any alignment of stack addresses. The
getter theorems use their own Open9 paths, field-read widths and backed
input domains. Use their per-body trace certificates for those
observations. The ELF inventory replay establishes artifact provenance
for the checked-in timeout slices.
[Body checks](../../Silmaril/Elf/Body/Checks.lean) ·
[Canonical receipt replay](sqlite-canonical-pure.md#pinned-timeout-replay)

A second pinned pair from the diagnostic-predicates corpus (GCC `0x19350`,
Clang `0x1ee70`) both emit `BSR RAX, RDI; XOR EAX, 0x3f; RET` — 8 identical
bytes. BSR (`REX.W + 0F BD /r`) belongs to `Ext9.New` and is absent from
`Ext.Instr`, so `Ext.decode` returns `none` for the CLZ body:
`relativeListing` returns `none` for both, and `canonicalView` hits
`.error .decode` before `lowerInstruction` runs. The comparison is kept at
the byte level: `checkView (fun f => some f.entryRegion.bytes)` succeeds
(the view always returns `some`) and `body_eq_check` closes the `SharesView`
goal. `bytes_eq_of_relativeListing` is unavailable. The per-body `ClzCorrect`
proofs in `SqliteDiagnosticPredicates.Thms` establish independent
machine-level semantics for each compiler.

## `body_eq_check` tactic

```lean
macro "body_eq_check" : tactic =>
  `(tactic| exact checkView_iff.mp (by decide +kernel))
```

This tactic closes a `SharesView view f g` goal by kernel reduction.
It is never triggered by two failed projections: `checkView` returns `false`
when either side is `none`, so the `decide +kernel` step fails and the tactic
does not apply. Use it in a theorem where the reduction is expected to succeed;
fall back to `decide +kernel` on a named `checkView ... = true` lemma if the
kernel reduction is too slow at the call site.

```sh
lake build --wfail +Silmaril.Elf.Body.Checks
SILMARIL_REPLAY_MODULE=Silmaril.Elf.Body.Checks \
  lake env lean tools/compiler-explorer/Replay.lean
make check CHECK_TARGETS=+Silmaril.Elf.Body.Checks
```
