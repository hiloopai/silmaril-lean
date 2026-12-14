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
the complete pinned witness**. In particular, an exported kernel theorem instantiating the actual compiled source remains
acceptance work. The certificate for execution of the source prefix preceding
its prepared statement also remains open. These are reasons not to treat this development as closing the full
source-entry obligation or general Python/legacy/CPython parity.

## Exact pinned witness recovery and prefix reification

The checker’s documented path is rooted at `tests/python/programs/`, giving
[the exact source](https://github.com/koehlma/rigorous/blob/b7ff99372dd24845cf84e58c96b877f15764b276/tests/python/programs/original/k-python/programs/testclasses3.py).
GitHub’s contents API at the evaluation pin returned Git blob
`358cf0a19edbc35cad957d0727f5725b575edaf4`, verified against the commit tree
and the SHA-256 above. The previously attempted URL omitted `programs/`.
Source bytes and generated ASTs are not bundled here.

The proof-only [witness reifier](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/Witness/Defs.lean)
returns a `CheckedPrefix` only after all service checks succeed and its
prepare-hook SOS derivation is constructed using `prefix_iff`. It separately
reifies allocation rejection with an independent `RejectsAllocation` derivation.
Neither reifier is part of admission or execution.

The [targeted driver](../../scripts/check-python-prepared-hooks-proof.py) consumes
an explicitly supplied, hash-checked source file and reuses the #9637 observer
and stock recipes. Compiled Lean evaluation on the exact witness produced
certificates in all four captured profiles, with `a=1,b=2`, six visible events,
`__prepare__` then `__new__`, and allocation-phase `NameError: type`. There was
no init entry or `C` publication. An additional unchanged-source run with prior
`C=73` retained that binding. The four distinct projected controls completed
normally and entered all three hooks. These are **compiled evaluation results**
of proof-carrying checks, not an exported kernel theorem certifying the whole
source execution, nor a fresh CPython comparison. A direct kernel fixture
attempt did not discharge the concrete compiler-success proposition, so no
such theorem is claimed. General reflection and the preceding source-prefix
certificate remain open. Keep this increment draft pending acceptance review.

## Preceding source-instruction composition

The [prefix judgments](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/SourcePrefix/Defs.lean)
cover a finite sequence of successful `.classBody` instructions. The exact
witness has one such instruction before its prepared statement. Every rule
retains the actual complete effect, binding, heap and reached context; no rule
is defined by equality to the whole instruction runner.

The [kernel-checked composition header](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/SourcePrefix/Thms.lean)
provides `append_run`, `context_stable`, `prepared_rejection` and
`compiled_rejection`. These link a certified preceding instruction prefix to
the hook theorem and a checked compiled artifact's actual instruction stream.
Captured lookup, table, fuel and publication metadata are preserved by the
prefix; the compiled wrapper derives captured lookup rather than assuming it
again. Class-body service agreement remains an explicit rule premise. This is
not an independent SOS adequacy proof for that service.

The targeted probe now obtains its hook certificate from the reached prefix
context, rather than supplying a heap-only approximation. Its pinned-source
results remain compiled evaluation, not an exported exact-source kernel theorem.
The compiler-output decomposition and concrete certificates are still required
for that theorem.

The source-independent `Source.ScopeCertificate` interface now retains separate
collection and resolution equations. A local-only, externally supplied exact
source experiment reifies both phase outputs and checks the analyzer equation
in a downstream module. It also checks explicit lowering results, with
`Translation` proofs, for all three hook bodies. Generated source, scope and
output terms are not bundled here.

The local experiment now also checks the actual method-bearing class candidate,
module compiler result, linked backend table and instruction decomposition. For
the stock/builtin captured recipe, it constructs the reached first-class context,
independent prepare/allocation certificates and the composed Seeded runner
result, including retained `a=1,b=2`, allocation `NameError: type`, no init/new
publication and preservation of a prior `C=73`. These are kernel claims over the
emitted `Source.Module`, not a proved byte-to-AST translation or general parity.

Those exact-source certificates still depend on local, fixture-specific proof
inputs. They are not an exported library theorem or a source-only reproduction
procedure: a fresh checkout plus the pinned bytes cannot yet generate those proof
inputs. The public hash-gated probe above remains compiled evaluation. A public
source-only replay requires source-independent proof generation or independently
authored controls; neither fixture scripts nor generated corpus data are bundled.

The source-independent
[compiler-boundary consumer](../../Silmaril/Languages/Python/Compile/ModuleEntry/Functions/Run/Seeded/PreparedHooks/CompilerBoundary/Thms.lean)
uses owner-local equations without exposing their private implementations:
`ModuleClass.define_functionDef` rejects only the method-free alternative for a
method-bearing body; `Body.lowerBodyWith_assignAttribute_of_mutation` composes a
recognized mutation with a certified lowered tail. The consumer derives an
actual `Translation` and lowering equation from public scalar/operand checks,
preserving the supplied scope/frame identity. `LocalModules.reference_nil` and
`skip_local_module_assertion` additionally rule out only the local-module
alternative with an empty candidate list; they do not reject the assertion or
certify its other compiler alternatives. These are compiler-phase
statements, not whole-compiler success or runtime adequacy. The installed scope
equations for range generators are unchanged; no shared scope implementation or
existing exposure attribute was modified. Broad private-closure exposure is not
part of this increment.

## Source-only hook-lowering replay (partial pipeline)

`python3 -IB scripts/check-python-hook-lowering.py --source INPUT.py --sha256 HASH
--out FRESH_SOURCE_ROOT --overlay FRESH_OLEAN_ROOT --logs LOG_DIRECTORY` generates
and checks the hook-body lowering family from the supplied bytes, with no
external proof-input tree. Dependencies must first be built with the pinned Lake
toolchain. Use `--lake /path/to/lake` when it is not on `PATH`.

The script checks the hash before creating scratch roots, emits the AST with the
public emitter, constructs and checks lexical/tree analysis, and generates actual
`lowerBodyWith = .ok result` equations and `Translation` certificates. A separate
consumer checks those equations and audits their transitive axioms. It writes
proof-augmented owner copies only in the selected external scratch root; it does
not edit library owners or expose private implementations in the library.

This bounded generator selects direct synchronous methods of top-level classes.
It supports directly reducible bodies and at most one ordinary attribute store
per method, composing an automatically located store with its certified suffix.
Names, statement positions, operands and store values come from the input AST,
not witness-specific proof inputs. Unsupported input fails the check; the tool
does not change compiler admission. The independently authored
`tests/python/hook-lowering-control.py` varies names, classes and store positions.

This is a **source-only replay of the lowering family**, not a source-only
whole-compiler or runner acceptance gate. This gate alone does not cover
method-candidate recognition or dependent module dispatch; the next section
adds bounded source-only method recognition. Byte-to-AST soundness and additional
runtime profiles remain unproved.
Generated source/AST, scope trees, lowered terms, diagnostics and scratch
certificates must stay outside the repository.

For the already documented pin, the lowering-family replay command is:

```sh
python3 -IB scripts/check-python-hook-lowering.py \
  --source /path/to/testclasses3.py \
  --sha256 ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b \
  --out /tmp/hook-source-fresh --overlay /tmp/hook-olean-fresh \
  --logs /tmp/hook-logs
```

This generates three checked body-lowering equations and checks them in a
separate downstream module. The original control also generates three equations,
including a renamed Unicode attribute; pass its independently computed SHA-256
and distinct fresh scratch roots to the same command. Supplying the wrong hash
must refuse before creating either scratch root. No external proof-input path
is accepted by this tool.

## Source-only ordered method recognition (partial pipeline)

The next bounded gate composes the lowering generator with actual ordered
`ModuleClass.defineMethods?` recognition:

```sh
python3 -IB scripts/check-python-hook-methods.py \
  --source /path/to/testclasses3.py \
  --sha256 ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b \
  --out /tmp/method-source-fresh --overlay /tmp/method-olean-fresh \
  --logs /tmp/method-logs
```

It accepts no external proof inputs. It derives class/scope/method indices from
the parsed input, proves the reserved-prefix guard with the public
`String.startsWith_string_eq_false_iff` lemma, and projects certified lowering
results through `toOption.unattach` at the original named scope/frame types.
Backward composition of the actual private hook recognizer preserves those
identities. It rejects the ordinary-method alternative before proving the actual
ordered `defineMethods? = some (.hooks result)` equation. Separate equations
check hook-kind order and original method paths. A separate imported consumer
checks the resulting equations; transitive axioms are audited.

This generator currently requires exactly one selected hook class with 2–3
contiguous, undecorated hook methods, a single named base, and positional formals
plus a keyword collector. The actual recognizer still checks arities, distinct
kinds, captures, paths and metaclass compatibility. Unsupported shapes or failed
compiler checks fail the gate, without extending compiler admission. Lowering
retains the preceding section's bounds.

The independent `tests/python/hook-method-recognition-control.py` varies hook
count/order, shifts scope and code indices with an earlier class, and exercises
Unicode class/attribute names. AST names are not interpolated as Lean code:
only whitelisted compiler hook names and numeric indices enter generated syntax;
other names and literals pass through the public AST emitter and typed source
projections. Generated owners only append proof scaffolding/imports; original
executable declarations and visibility remain unchanged.

Method recognition no longer needs the local manual proof-input scripts for
this bounded gate. The generator also proves the actual root scope-child lookup,
child-path identity, and rejection of the preceding method-free candidate using
the existing public `define_functionDef` lemma. **Dependent module dispatch
remains incomplete without a checked suffix**. The next gate consumes these
facts and composes the actual class branch under updated receiver metadata,
with that recursive suffix equality as an explicit premise. The prepared-class branch,
trailing assertion, whole compiler/linker and concrete runner certificates are
not yet publicly source-only. No byte-to-AST or additional-profile claim follows.

## Source-only method-class `lowerPlan` dispatch

```sh
python3 -IB scripts/check-python-hook-dispatch.py \
  --source /path/to/testclasses3.py \
  --sha256 ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b \
  --out /tmp/dispatch-source-fresh --overlay /tmp/dispatch-olean-fresh \
  --logs /tmp/dispatch-logs
```

This bounded gate invokes source-only method recognition, then generates an
actual **full dependent result equation** for `lowerPlan` at that method-bearing
class. Class, scope and suffix positions come from the input AST; the unchanged
method-recognition control exercises a preceding class and shifted indices.

`replayDispatchAfter receivers` explicitly adds the class name to `classes` and
filters same-owner entries from `classSuiteConstructs`; all other receiver
fields remain unchanged. This is also the compiler's update for a `.hooks`
result, which does not alter the linked setter/getter flags. The equation is
universal over initial receiver metadata and over a recursively checked suffix,
with the **explicit premise**
`lowerPlan tree nextIndex rest (replayDispatchAfter receivers) = .ok tail`.
The conclusion is the actual `lowerPlan = .ok (replayDispatchResult tail)`;
its result contains both the method-class action prefix and the real
`Translation.classDefMethod` proof composed with `tail.property`.

The proof splits actual dependent child/candidate matches, substitutes their
identities using the checked lookup, alternative-rejection and ordered
recognition equations, and only then consumes the suffix equality. It never
reconstructs a replacement scope or unfolds its frame into a new representation.
A separate imported consumer checks the equation and its transitive axioms.
Only scratch owner copies receive new proof scaffolding; original declarations
and attributes remain byte-identical.

**The suffix premise is not discharged by this gate.** This does not yet prove
the initial prefix of the unchanged control, the subsequent prepared-class
branch or trailing assertion, aggregate `check`/`Run.compile`, linking or runner
execution. The script accepts no external proof inputs and publishes no emitted
fixture data. Shape bounds, public dependency prerequisites, hash refusal and
byte-to-AST limits remain those of the preceding gates.

## Focused checks

```sh
lake build +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Examples +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.CompilerBoundary.Thms --wfail
python3 -IB scripts/check-python-prepared-hooks-proof.py --source /path/to/testclasses3.py --output /tmp/prepared-proof.json
```

No broad corpus replay is required for these new proof-only modules. Axiom
inspection must include all exported statements and example theorems; no
`native_decide`, `sorry` or additional axioms are permitted. These modules are
not imported into executable runtime closures.
