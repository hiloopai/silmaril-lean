# Compiling non-stack control flow to Forsp

The compilers emit object lists for the [shared Forsp machine](../../../Silmaril/Calculi/Forsp/Thms.lean).
The [expression and λSSA](../../../Silmaril/Calculi/ForspControl/Thms.lean),
[let-family](../../../Silmaril/Calculi/ForspControl/Let/Thms.lean) and
[λRTL](../../../Silmaril/Calculi/ForspControl/RTL/Thms.lean) interfaces
give forward simulations of finite successful source evaluations. Names below
are in `Silmaril.Calculi.ForspControl`.

| Source judgment | Compiler | Soundness theorem | Stack result |
| --- | --- | --- | --- |
| `Expr.Eval` | `expr 0` | `expr_sound` | Value |
| Isotope λSSA `Tm.Eval` | `term 0` | `term_sound` | Value |
| Isotope λSSA `Region.Eval` with `Follow` | `region 0` | `region_sound` | Encoded exit and value |
| Isotope `LetSeq.Semantics.Eval` | `letSeq` | `letSeq_sound` | Value |
| Isotope `LetCase.Semantics.Eval` | `letCase` | `letCase_sound` | Value |
| Isotope `LetIter.Semantics.Eval` | `letIter` | `letIter_sound` | Value |
| λRTL `Region.evalRTL` | `RTL.region` | `RTL.region_sound` | Encoded exit and atom |
| λRTL `Loop.Region.evalRTL` | `RTL.structured` | `RTL.structured_sound` | Encoded exit and atom |
| λRTL `CFG.Cyclic.runFuel` or `run` | `RTL.graph` | `RTL.graph_sound` or `RTL.graph_mem` | Encoded exit and atom |

## How a branch runs

[The Forsp article](https://xorvoid.com/forsp.html) defines these words.
The [compiler](../../../Silmaril/Calculi/ForspControl/Defs.lean) installs the
corresponding closures in order, with distinct names for library words,
scratch bindings and source variables.

```text
($x x)                     $force
(force cswap $_ force)     $if
($f $t $c $fn ^f ^t ^c fn) $endif
^if (condition) (yes) (no) endif
```

`^if` fetches the closure without calling it. `endif` rearranges the three
thunks and calls the saved function. The test runs once, with both branch
thunks below it. On true, `cswap` puts the false thunk on top. On false, the
true thunk is already on top. The word discards the top thunk and forces the
other. `choose_sound` needs a run of just that arm. The test may change the
world but must preserve its stack suffix.

`Expr` uses a Boolean test represented by an injection of unit. λSSA cases
can carry arbitrary payloads. The compiler binds the scrutinee once, tests its
tag and binds its payload in the selected arm. Each lexical scope is a closure
call. Free variables come from the read-only input. Local de Bruijn indices
become distinct lexical levels. A pair binder introduces the left component
first and the right component at index zero.

## Jumps and iteration

[Native λSSA](../../../Silmaril/SSA/Isotope/LambdaSSA/Defs.lean) has two
independent index spaces. A jump to label `k` with value `v` returns
`inr^k (inl v)`. The decoder satisfies `decode_transfer` for every payload.
A CFG installs a driver thunk that accepts a copy of itself. It strips one
right injection per skipped block. A left injection selects a block, which
receives the payload at index zero and returns the next transfer. The driver
calls itself in the captured environment. If no block matches, the remaining
transfer carries the external label with the local arity subtracted. Nested
CFGs and transfers to the same or an earlier block use the same code.

The [let compilers](../../../Silmaril/Calculi/ForspControl/Let/Defs.lean)
compose the repository's `SeqCase.embed`, `CaseIter.embed` and
`IterSSA.compile`. The return continuation jumps to exit zero, which the
compiler unwraps. `IterSSA.Vars.Relates` requires the input slots to agree
with the source free and bound environments. The source loop uses a left
injection to finish and a right injection to continue. Compilation never
takes an iteration budget.

## Overwritable registers

The [λRTL compilers](../../../Silmaril/Calculi/ForspControl/RTL/Defs.lean)
use the operational λSSA translations of
[named joins and full-table CFGs](../../../Silmaril/SSA/LambdaRTL/StatefulSSA/Thms.lean)
and [structured loops](../../../Silmaril/SSA/LambdaRTL/StatefulSSA/Loop/Thms.lean).
The Forsp world is the entire register file. A block parameter writes to the
store at the jump site. A nonrecursive join does not bind its own label in
its handler. A loop does. A flat CFG resolves each jump against the full
table, taking the first match even for duplicate labels.

The model supplies arbitrary `Option` operations on a carrier of atoms.
The unbounded results use its `Part` lift. All three store simulations
preserve the complete final register file and require no freshness or
single-assignment assumptions. The exit label is numbered by the supplied
function `exit : K → Nat`. Use an injective numbering to distinguish all
external labels. For the named lexical reading of structured regions,
`RTL.lexical_sound` recovers the label and payload under `NoClobber`, which
holds for dominance-scoped SSA. That extra premise is unnecessary for
Isotope λSSA, whose lexical rules are simulated directly.

## Machine contract and limits

`Returns` gives a counted `Forsp.Runs` to `.done` for every initial stack
suffix. The final store contains the original library environment, one boxed
result above that suffix, and the exact final source world. The assumptions
are a source derivation and `Supports` for the supplied primitive relation.
`spec_supports` works with arbitrary stateful, partial or nondeterministic
instructions. `handler_supports` specializes to an executable partial
function. `Returns.run` then guarantees success at every sufficiently large
budget in `Forsp.run`.

`prelude_sound` shows that executing the three word definitions constructs
the library from just the primitive dictionary, preserving the stack and
world. `Returns.withPrelude` and `Returns.runWithPrelude` prepend this
initialization to any of the simulations. The executable checks start with
the primitive dictionary.

This is a generic Forsp profile with structural allocation, tagged literals,
read-only input and operations on individual values. Only a source instruction
can change the world. No primitive runs a term, follows a jump or forces a
branch. The binding words use the core's `pushName` and `popName`.
The [C interpreter](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c)
is the reference for the reader expansions, closure capture and conditional
swap. The theorems concern object code in the shared Lean machine. They make
no claim about parsing, C allocation identities or execution by the C binary.

The [control category](../../../Silmaril/Calculi/ForspControlCategory/README.md)
proves the converse for λSSA terms and regions, named acyclic λRTL regions
and flat cyclic CFGs under a stronger primitive contract. It also proves
composition and translation of output equations and refinements. These
results concern finite successes. For the simple expression language,
the source conditional requires a Boolean, while the target tag test
accepts either injection with any payload. A failed executable instruction
signals an error. A source relation with no transition gives no success
premise. The unary label representation and saved call frames can be costly.
There is no bound on code size, memory or execution time here.

## Reproduce

```sh
lake build --wfail +Silmaril.Calculi.ForspControl.Examples +Silmaril.Calculi.ForspControl.RTL.Examples
```

The [executable checks](../../../Silmaril/Calculi/ForspControl/Examples.lean)
cover an unselected invalid instruction, both sum branches, pair order,
stateful iteration, a backward jump and lexical capture inside nested CFGs.
`countdown_runs` proves the result and call count for every natural number.
The [RTL checks](../../../Silmaril/Calculi/ForspControl/RTL/Examples.lean)
observe register clobbering across a join, a self-recursive handler and a
two-block countdown with a backward jump and a shadowed block label.
For inputs zero through eight they compare the label, argument and two
registers with the native cyclic interpreter. Its budget counts transfers,
while the Forsp budget counts machine transitions.
