# Bounded captured prepared-hook observations

The proof-only [judgments](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/Defs.lean)
and [theorem header](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/Thms.lean)
cover allocation-hook rejection after a successful checked preparation prefix.
They do not change compiler admission, hook execution or builtin supply.

## Judgments and hypotheses

`Prefix` is an inductive, fuel-indexed execution judgment over the existing
independent `Executor.StepWith` rules, not a relation defined by running the
selector. Its rules are zero fuel, one SOS step, and early stop with no SOS
successor. The event list concatenates each optional label in order. Silent
steps consume fuel. `prefix_iff` proves both directions against `runPrefixWith`
for every state, including residual live states, native faults and completed
states. `invoke_rejected_iff` gives both directions for defined hook rejection,
with its actual phase, events and final heap; exhaustion and native faults
cannot satisfy it.

`CheckedPrefix` exposes successful service checks separately: header selection,
prepare-hook execution, dictionary result checking, prepared body execution and
allocation-call preparation. It retains every intermediate heap, invocation and
namespace object. Header/body lookup uses the module session. Each entered hook
uses `generatorGlobals` at its entry heap, retaining the actual captured object.
The entry heap is not substituted for later reached heap state.

`RejectsAllocation` requires an independent SOS prefix ending in a defined
allocation-hook exception. `allocation_rejection` proves that this derivation
produces the actual `runPreparedClass` result, with concatenated prepare and
allocation events. `caller_stops` proves delivery through the Seeded caller,
including its captured exception lookup, the final heap, ordered global-write
settlement and clearing, and skipped instruction tail. The statement does not
publish a class result. Explicit hook global writes still take effect;
`prior_bindings` states preservation of the entire prior module namespace when
the final global-write log is empty. Existing prepared dictionary mutations
remain in the heap, not reconstructed from fixture constants.

`compiled_entry` lifts this to `runWithFrameBuiltins` for a compiled artifact
whose first instruction is the selected prepared statement. `Compiled source`
is the existing checked compiler certificate. The instruction decomposition
is explicit. This does **not** erase preceding module execution or prove that
an arbitrary source reaches such an entry. Whole-statement reflection is not
claimed; the reverse theorem is at the bounded hook boundary.

## Regression provenance and remaining acceptance work

The motivating installed witness is the archived corpus entry
`original/k-python/programs/testclasses3.py` at the
[research evaluation revision](https://github.com/koehlma/rigorous/tree/b7ff99372dd24845cf84e58c96b877f15764b276),
SHA-256 `ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b`.
The [installed #9637 audit](https://github.com/hiloopai/silmaril-lean/pull/9637#issuecomment-7508194789)
records prepare then allocation entry, retained `a=1,b=2`, and a captured
`NameError: type` at hook line 16 delivered at module line 26, without init entry
or publication. The existing
[checker](../../scripts/check-python-captured-class-hooks.py)
keeps captured and projected supplies distinct.

The new [small Lean controls](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/Examples.lean)
prove missing-name execution for arbitrary reached heaps, phase-sensitive
classification, absence of stock fallback in a captured dictionary, and legal
module-global shadowing. They are **not an instantiation of `CheckedPrefix` for
the complete pinned witness**. In particular, proof fixtures for the actual
prepared dictionary containing `a=1,b=2`, all three entered hook phases and a
prior `C` in that compiled source remain acceptance work. The certificate for
execution of the source prefix preceding its prepared statement also remains
open. These are reasons not to treat this development as closing the full
source-entry obligation or general Python/legacy/CPython parity.

## Focused checks

```sh
lake build +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Examples --wfail
```

No broad corpus replay is required for these new proof-only modules. Axiom
inspection must include all exported statements and example theorems; no
`native_decide`, `sorry` or additional axioms are permitted. These modules are
not imported into executable runtime closures.
