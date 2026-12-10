# Bounded predecessor functions in TLA+

Import [`DataElab.NamedFunctions.Thms`](../../../Silmaril/Logic/Temporal/TLA/DataElab/NamedFunctions/Thms.lean).
A `Definition` supplies the value at zero and an ordered list of successor
bodies. Each body either returns the preceding value or replaces an existing
key of it with a supplied value. A list of length `n` declares exactly the
tagged integer interval `0 .. n`. The singleton interval admits the base case
alone. The step list contains tagged data and a choice of the two body forms.

## Reference rule

*Specifying Systems* introduces `f[x \in S] == e` in §5.5 and presents the
ordinary constructor and named form in §16.1.7. Section 6.3, equation (6.3),
defines the named form as `CHOOSE f : f = [x \in S |-> e]`. If the equation
has no witness, that choice can yield an unspecified value. Sections 16.1.5
and 17.4 give the same abbreviation inside LET, where the body of IN sees
the resulting definition in the enclosing context. Section 17.5.4 uses
the same equation for global and LOCAL module declarations.
[§5.5](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=72) ·
[§6.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=85) ·
[§§16.1.5, 16.1.7](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=317) ·
[§17.4](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=344) ·
[§17.5.4](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=348)

`Definition.FixedPoint` is the equation over tagged values with
`Graph.ofFn` as the anonymous constructor. In the positive case `i + 1`,
the predecessor `i` is in the interval and `Nat.lt_succ_self` proves the
strict decrease. Graph extensionality and induction on the index establish
existence and uniqueness on the exact domain. `Definition.choose_eq`
identifies the book's CHOOSE with that graph for any `ChoicePolicy` on the
tagged carrier. The unrestricted CHOOSE rule remains available at the
mathematical value layer for other predicates.
[Tagged graph laws](tla-functions.md)

## WriteThroughCache.vmem

The bridge captures the state values `wmem` and `memQ = Value.tuple entries`.
The following equations check the interpretation of the local function and
its use, including the order of the branches.

| Pinned expression | Checked equation |
| --- | --- |
| `0 .. Len(memQ)` | `vmem_rhs_domain` identifies the declared domain using the existing sequence and interval laws. |
| `IF i = 0 THEN wmem` | `vmem_rhs_zero` gives the result at zero for every candidate. |
| `memQ[i][2].op = "Rd"` and both uses of `f[i-1]` | `vmem_rhs_succ` uses one-based graph selection at key `j + 1`, component 2, and the string key `"op"`. Subtracting 1 on that positive integer gives exactly the recursive key `j`. |
| `[f[i-1] EXCEPT ![memQ[i][2].adr] = memQ[i][2].val]` | The same equation uses the landed singleton EXCEPT law with the request's `"adr"` and `"val"` fields. |
| `IN f[Len(memQ)]` | `vmem_eq_choose_apply_len` selects the last key of the unique local graph. |

The branch equation holds for any candidate and every positive key of the
declared interval. It uses the fixed policy supplied for graph application
and update. For reference readings that rely on the queue schema, each
entry has its request at component 2 with an `op` field, and the write
branch selects `adr` and `val` from that request. The tagged operations
carry their existing unspecified outcomes on malformed operands. The contract is pointwise in the supplied state values.
[Book Figure 5.5b and §5.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=76) ·
[Pinned WriteThroughCache lines 54–61](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L54-L61)

## Source profile

`NamedFunctions.Source.checkSelected` takes a root registry entry and its
original operator unit index. It keeps the parsed root intact, resolves its
imports and the selected body, and checks the levels of the selected nullary
state operator. The function name is in scope in its recursive body and the
IN expression. The single index binder
is in scope in the function body. The declared domain uses the preceding
scope. The level checker infers the named value's level with self at constant
level, then checks the body again with self at the inferred level.
[Source checker](../../../Silmaril/Logic/Temporal/TLA/DataElab/NamedFunctions/Source/Defs.lean)

Ordinary collection lowering supplies the bound, function body and IN
expression. The checker matches their expanded shape and verifies the exact
resolved identities of `..`, binary `-` and `Len`, the two state variables,
and all recursive and index witness uses. It admits the zero/read/write
shape in the table above, including renaming of the lexical binders. The
certificate ties the inspected syntax to the evaluator term. At every
positive integer key in the interval, `predecessor_key` proves that the
checked subtraction yields a smaller key still in the interval.
[Pinned Naturals](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla) · [Pinned Sequences](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla)

The collection evaluator runs the resulting anonymous function under CHOOSE
and applies the chosen graph in IN. With a tuple-valued source queue,
`CheckedVMem.eval_eq_choose_apply_len` identifies the predicate for every
candidate, and `CheckedVMem.eval_eq_vmem` applies the existing uniqueness
theorem. Both state inputs come from the source valuation at their resolved
IDs. The theorem allows an arbitrary target valuation. The depth bound
limits ordinary syntax expansion. The predecessor computation uses the
checked decreasing index.
[Source theorem API](../../../Silmaril/Logic/Temporal/TLA/DataElab/NamedFunctions/Source/Thms.lean)

The WriteThroughCache gate first resolves unit 12 against all three intact
`EXTENDS` sources. It checks the `MemoryInterface` declaration origins and
the `Sequences` unit 0 `LOCAL INSTANCE Naturals` plan. That plan reuses the
original Naturals identities inside Sequences and keeps them local. The bound
and both recursive branches refer to the original Naturals `..` and binary
`-` declarations. Both calls to `Len` refer to its original Sequences
declaration.

The semantic pass supplies the existing interpreted signatures for Naturals
and Sequences, matched to the declarations by module identity, name, and
arity. It keeps the real `MemoryInterface` import. The upstream placeholder
definitions supply declaration evidence only. The certificate uses the original
`vmem` LET and the original `wmem` and `memQ` variable sites. The small
projection from #5394 also runs as a regression.
[Operator selection](tla-module-resolution.md#selecting-a-root-operator) ·
[Selection and origin checks](../../../tests/semantics/tla-named-functions/WriteThroughCache.lean)

### QLen assumption

The same intact graph resolves `ASSUME (QLen \in Nat) /\ (QLen > 0)` at unit 2
and checks both `QLen` references against the constant at unit 1. The fixture
checks `Nat` and `>` against Naturals units 0 and 6. Under the interpreted
signatures they use Naturals members 0 and 5. `>` applies the tagged strict
comparison in reversed operand order. Naturals membership uses the tagged
natural-number set. The source gate checks the expanded term's shape and Lean
proves that its obligation holds exactly when the rigid value of `QLen` is a
positive tagged integer. The parsed imports also check the original assumption
at constant level. The interpreted profile supplies levels and denotations for
the admitted operators when lowering. For non-integer comparison
operands the adapter uses the existing tagged policy with reversed operands.
[Pinned Naturals declarations](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Naturals.tla#L15-L22) ·
[Pinned integer comparison](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/module/Integers.java#L107-L121) ·
[Tagged comparison](../../../Silmaril/Logic/Temporal/TLA/DataElab/Tagged/Defs.lean) ·
[Source gate and obligation law](../../../tests/semantics/tla-named-functions/WriteThroughCache.lean)

`Assumptions.lower` selects an anonymous unit from a whole checked registry or
an assumption selection and expands it with the existing data evaluator.
`Obligation.holds` requires the evaluated value to hold for all flexible
valuations at the supplied rigid assignment and external interpretation.
Callers can include that proposition among their model premises. Named
assumptions and INSTANCE substitution of assumptions remain outside this
interface. The proof front end uses its own premise model.
[Assumption API](../../../Silmaril/Logic/Temporal/TLA/DataElab/Assumptions/Defs.lean) ·
[Proof obligations](tla-proof-front-end.md)

### Whole-module limits

| Original declaration or edge | Current limit |
| --- | --- |
| WriteThroughCache unit 3, `M == INSTANCE InternalMemory WITH mem <- wmem` | The intact graph resolves and level-checks all units, including the original `Sequences.SelectSeq` and both root theorem statements. `M` implicitly forwards the inherited four-argument `Send` and `Reply` by their `MemoryInterface` declaration IDs. Whole-registry selection of `Init` at unit 4 replays `M!IInit` with `mem <- wmem`. |
| Memory unit 0, `Inner(mem, ctl, buf) == INSTANCE InternalMemory` | The parsed host's `LM!Spec` lowers the original `Spec` at unit 1, including `IInit` and bracketed `INext`. The gate proves the hidden behavior equation and, at `InternalMemory` unit 8, the original `ISpec => []TypeInvariant` under the same tagged premises. |

The Memory gate checks full lowering through `LM!Spec` and
`Inner(mem, ctl, buf)!ISpec`. The kernel checks the `IInit` equation over
arbitrary tagged behaviors with all three original `\EE` binders and the
visible `memInt` read. With set-valued `Adr` and `Val`, it also proves that
membership in the original `MemoryInterface.MReq` at unit 2 is membership in
either the read record set or the write record set. The `Req` equation uses
that schema and passes the current and next `memInt` to the captured `Send`.
`Do` checks the write tag on the current buffered request and reads current
memory in the other arm. `Rsp` passes the current buffer entry and both
`memInt` endpoints to the captured `Reply`. The `INext` equation combines
these branches under the original `Proc` bound.
The bracketed equation adds stuttering on `<<memInt, mem, ctl, buf>>`. With
set-valued `Proc`, `Adr` and `Val` and Boolean interface results, the hidden
behavior equation requires a witness with `IInit`, bracketed steps throughout,
and a `memInt` trace matching up to stuttering.
[Memory replay and equations](../../../tests/semantics/tla-temporal-source/InstanceReplay.lean)

### WriteThroughCache Next and Spec

The temporal predecessor profile lowers the original `Init`, `Next` and
`Spec` at zero-based units 4, 16 and 17 of the same six hash-checked parsed
modules. It keeps the original `QLen` assumption and both theorem statements
in the graph. The exact action shape is

```text
(∃ p ∈ Proc, Req(p) ∨ Rsp(p) ∨ RdMiss(p) ∨ DoRd(p) ∨ DoWr(p) ∨ (∃ a ∈ Adr, Evict(p,a)))
∨ MemQWr ∨ MemQRd
```

Here the existentials and disjunctions describe the endpoint equation. The
kernel shape check also retains the original grouping. The lone `Do` name
belongs to `InternalMemory.INext`. The `Spec` shape is the original
`Init /\ [][Next]_<<memInt, wmem, buf, ctl, cache, memQ>>`. The behavior
equation gives the `IInit` constraints, the nested `NoVal` cache and the empty
queue at state zero, and requires a branch or equality on those six
coordinates at each step. The disjunction equation assumes that the tagged
invalid-value policies for binary and list disjunctions never produce TRUE.

The endpoint equation specializes `Req` and `Rsp` to the captured
`MemoryInterface.Send` and `Reply` with both `memInt` endpoints, the original
`mem <- wmem` replacement, and the unchanged cache and queue. It assumes
set-valued `Adr` and `Val`, Boolean interface results, and a tuple-valued
source queue for the `vmem` equation in `MemQRd`. Both queue branches keep the
original expanded `Tail` CASE and their source guards, updates and frame
constraints. The processor equation retains the interpreted source terms
for `RdMiss`, `DoRd`, `DoWr` and `Evict`.

The adapter interprets the pinned Naturals tool stubs by their parsed
declaration IDs. Within the certified predecessor it uses the tagged sequence
length at the parsed `Len` ID. Other `Len` calls, `Head`, `Tail`, and
`Append` expand from the parsed Sequences definitions. The abstract
`Send` and `Reply` interpretations and the `QLen` assumption are separate
from the standard-operator interpretations. The scope regression checks
the original home binder, the captured flexible coordinates, an enclosing
rigid witness and a LET inside a bracketed action. Prime moves the
predecessor's flexible reads to the target. An INSTANCE actual that expands
to a composite queue expression is rejected by this certificate.

[Pinned Next and Spec](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L81-L87) ·
[Lean shapes and equations](../../../tests/semantics/tla-temporal-source/InstanceReplay.lean) ·
[Temporal source profile](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Predecessor/Defs.lean) ·
[Tail lowering](tla-sequences.md#original-tail-body)

### WriteThroughCache state predicates

The same six-module hash gate lowers `TypeInvariant` and `Coherence` at their
original zero-based units 5 and 6. The fixture checks the resolved origins of
`Seq`, `Proc`, `MReq`, `NoVal`, `Nat` and `..` and reifies both full lowered
terms for kernel-checked shape and denotation equations. The original `Seq`
body expands as `UNION {[1..n -> S] : n \in Nat}`. The parsed `Nat` and `..`
tool stubs link to tagged natural numbers and integer intervals, respectively.
`MReq` expands to the source read and write record schemas. `NoVal` uses the
model's `CHOOSE` and is outside `Val` by its witness law.

The equations require `Proc`, `Adr` and `Val` to be tagged sets. The five
`TypeInvariant` conjuncts give four exact graph schemas and a finite queue:
each queue entry is the two-element tuple `<<p, r>>` with `p` in `Proc` and
`r` in `MReq`. Existence of that finite tuple characterizes membership in
the source `Seq` bound at every value. `Coherence` quantifies independently
over two processors and an address. Its four cache reads use the fixed graph
application policy. If both values differ from `NoVal`, they must agree.

The `RdMiss` and `DoWr` endpoint equations expose the strict capacity guard
and the exact enqueue payload for the safety proof.
[Enqueue equations](tla-sequences.md#writethroughcache-enqueue-actions) ·
[Pinned predicates](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L12-L21) ·
[Pinned Seq body](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/Sequences.tla#L20) ·
[Lean shapes and equations](../../../tests/semantics/tla-named-functions/CachePredicates.lean)

### WriteThroughCache safety

`write_through_cache_safety` proves `Spec => [](TypeInvariant /\ Coherence)`
for the original anonymous theorem at zero-based unit 18. The hash gate checks
that its three operands resolve to `Spec`, `TypeInvariant`, and `Coherence` at
units 17, 5, and 6. The Lean statement composes the denotation of the original
temporal formula with the checked denotations of those state definitions.

The induction strengthens the five type conditions with the request record
schema for every busy or waiting buffer and agreement of every present cache
entry with `vmem`. The `vmem` certificate identifies the exact source predecessor
with a left fold in queue order. Appending a read or removing a read leaves
the view unchanged. Appending a write updates the view at the requested
address. Committing the head write to `wmem` and removing it preserves the view.
`MemQRd` fills from the current view, and `DoWr` updates the writer and each
cache that already holds the address. The proof covers `Req`, `Rsp`, `RdMiss`,
`DoRd`, `DoWr`, `Evict`, `MemQWr`, `MemQRd`, initialization and stuttering of
the original six-coordinate tuple. Both expanded `Tail` CASE expressions
use the original binder and evaluate to the tuple of remaining entries.

The model premises are tagged sets for `Proc`, `Adr` and `Val`, a positive
natural `QLen` as in the source assumption, Boolean-valued instances of the
captured `Send` and `Reply`, and invalid binary and list disjunction branches
that never return TRUE. The last premise is satisfied by returning FALSE on
those invalid operands and lets the Next equation extract a true disjunct.
The proof uses the fixed tagged choice, application and collection policies
and the pinned standard numeric interpretations. The data sets may be
infinite and the interface state and initial interface set are supplied by
the model.

[Pinned root theorem](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L88-L89) ·
[Lean proof and axiom audit](../../../tests/semantics/tla-temporal-source/InstanceReplay.lean) ·
[Source gate](../../../tests/semantics/tla-temporal-source/check.py)

### WriteThroughCache refinement

`write_through_cache_refinement` proves the second anonymous theorem
`Spec => LM!Spec` at zero-based unit 20. The predecessor profile lowers the
entire statement from the six hash-checked modules and checks that the right
operand resolves through `LM` at unit 19 to `Memory.Spec` at unit 1. Lean
checks equality of the interpreted operands with the existing `Spec` and
`Memory.Spec` formulas. The latter equality covers `Inner(mem, ctl, buf)!ISpec`,
the three original `\EE` binders, the captured interface bindings, and the
current and primed endpoint reads.

The synchronized behavior witness keeps the original state at each index and
supplies `vmem`, the controller with `waiting` mapped to `busy`, and the
concrete buffer as the three hidden values. `Req` and `Rsp` match their Memory
actions with the same `memInt` endpoints. `DoRd` matches `Do` by the invariant
relating present cache lines to `vmem`, and `DoWr` matches `Do` by the
queue-append fold law. `RdMiss` appends a read and changes `busy` to `waiting`,
which preserves the mapped memory and controller. `Evict` only changes the
cache. `MemQRd` fills the cache and drops a read, and `MemQWr` commits the
head write to `wmem` before dropping it. Both use the checked source `Tail`
equations and preserve the mapped memory. All four actions and concrete
tuple stuttering preserve the abstract observation `<<memInt, mem, ctl, buf>>`.

The theorem uses the tagged model premises above, including the positive
natural form of the original `QLen` assumption. The Boolean interface
premise follows the commented contract in `MemoryInterface`. The disjunction
premise restricts the tagged model's treatment of invalid operands. The proof
derives the strengthened invariant from the concrete `Spec` and uses reflexive
stutter equivalence to discharge the three nested hiding operators. The proof
lives in the source regression because both operand denotations are generated
from hash-checked inputs there. The general predecessor statement selector is
a library API.

[Pinned theorem](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L91-L92) ·
[Lean proof and axiom audit](../../../tests/semantics/tla-temporal-source/WriteThroughCacheRefinement.lean) ·
[Statement selector](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Predecessor/Defs.lean)

Other recursive bodies and top-level named functions remain open.
[SelectSeq source adapter](tla-sequences.md#selectseq) ·
[Pinned INSTANCE checks](../../../tests/semantics/tla-named-functions/WriteThroughCache.lean) ·
[Instance contract](tla-module-instantiation.md) ·
[Pinned MemoryInterface](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/MemoryInterface.tla) ·
[Pinned InternalMemory](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/InternalMemory.tla) ·
[Pinned Memory](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/Memory.tla)

### MemQRd action

The regression resolves the same six parsed modules, including `QLen` and the
unchanged WriteThroughCache units. The action selector level-checks that graph and links
the admitted pinned Naturals declarations to the tagged numeric primitives by
their resolved IDs. The `vmem` expansion links the original `Len` reference to
the existing sequence primitive and certifies the same CHOOSE term as the state
selector. The action allocates the CHOOSE, index and old-value witnesses in the
enclosing action's slot supply.

For a tuple-valued current queue, the exact endpoint equation checks that the
queue is nonempty, the head request has operation `"Rd"`, the target queue is
the value of the original expanded `Tail(memQ)`, and the target cache is the
current cache updated at `[p][r.adr]` with `vmem[r.adr]`. Both keys and the
predecessor memory come from the current state. The equation includes equality
of the `<<memInt, wmem, buf, ctl>>` endpoint observations. The separate prime
probe reuses the same pinned `vmem` in a fresh lexical scope. In that probe
`vmem'` reads target memory and target queue while `p` and `r.adr` remain
current-state reads. The original `QLen` assumption is retained in the graph
and is unused in the endpoint equations.

[Pinned MemQRd](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/CachingMemory/WriteThroughCache.tla#L69-L75) ·
[Endpoint equations and scope regression](../../../tests/semantics/tla-named-functions/MemQRd.lean) ·
[Predecessor endpoint laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/NamedFunctions/Source/Thms.lean) ·
[Tail source profile](tla-sequences.md)

## Checks

```sh
python3 -I tests/semantics/tla-named-functions/check.py
python3 -I tests/semantics/tla-named-functions/check.py --sany
python3 -I tests/semantics/tla-temporal-source/check.py
```

The gate verifies SHA-256 pins for all six source files at one upstream
revision. Controls cover skipped bodies, duplicate declarations, anonymous
INSTANCE scope, assumption and primitive identities, alpha-renaming,
non-decreasing indices and lexical scope. It audits the QLen, predecessor and
CHOOSE declarations' axiom closures. The temporal source gate audits the
Memory replay equations. The value examples cover the empty queue,
reads interleaved with repeated writes, and a candidate with the wrong domain.
The optional SANY comparison builds the SHA-256-checked reference archive
with Java and Ant, then compares verdicts for the same parsed operator
application and substitution cases and the intact roots. It also compares the
`SelectSeq` summary and selected levels in the accepted call fixtures,
`Memory`, and `WriteThroughCache`.
[Checked examples](../../../Silmaril/Logic/Temporal/TLA/DataElab/NamedFunctions/Examples.lean) · [Pinned-source check](../../../tests/semantics/tla-named-functions/check.py)
