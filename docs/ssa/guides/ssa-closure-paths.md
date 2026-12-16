# Infinite paths of typed closure conversion to ordinary SSA

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md` §§3–4 and §5 item 8) and the underlying Lean calculi,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. See the [source
notice][notice] and the [typed closure compiler][closure] for attribution
and the higher-order scope question. The operational interpreters, path
theorems and examples here are new Silmaril work.

**An infinite execution of the emitted ordinary graph exists exactly when
the typed CPS program makes infinitely many calls.** The correspondence
preserves each ordered history of primitive invocations and replies.
It includes loops that eventually perform no more effects.

## What executes

[Registers.machine][regs] takes the runtime and `P.ordinary`. At node
`n` it loads the globally named inputs of the original `G.blk n`, adds
the incoming argument, runs the bindings in order, and evaluates the
selected terminator. The file retains the parameter and locals from
the latest completed visit to each block. The jump uses `Q.jmpName n`
and carries the selected payload. A missing register faults.
This interpreter takes **no dominance tree**.

A [path][inf] requires a single infinite sequence of completed block
transfers. Each block contributes its effects followed by one jump.
An event contains the opcode, typed operand and a reply certified by
`Runtime.effectOp`. A jump is the letter `none`. A pending invocation
is observable [before a reply][finite]. Pure instructions, including
the compiler's closure constructor and packet projection, are total
and emit no events.

The [source log][effects] evaluates a typed CPS body directly. A
[second interpretation][source] accounts for the extra jumps. A
selected case adds entry and join jumps. Dispatch adds these jumps
for each tag tested. A continuing activation ends with a result test
and a transfer to the loop. The [bound][cost] takes the larger branch
cost at each case, counts each completed effect once and adds the
final two transfers. It depends only on syntax and the code table.

On an infinite path let `c n` be the number of graph actions after
the first `n` activations, counting main first. Then

- `c 0 = 0` and `2 ≤ c (n+1) - c n ≤ Source.budget P`.
- At `c n`, removing jumps yields exactly the first `n` CPS logs
  concatenated in order.

These positions grow without bound. Administrative jumps cannot
sustain an infinite path after only finitely many calls. A silent
source loop still makes real calls. No bound on primitive latency,
capture depth or the number of pure instructions is asserted here.

## Proof index

Import [`Silmaril.SSA.SSAClosurePaths.Thms`][api]. Names below are
relative to `SSA.Closure` for `Program` and `SSA.Closure.Paths` otherwise.

| Question | Public results |
| --- | --- |
| Does a step follow a written edge? (§§3.1–3.3) | [`Registers.step_iff`, `step_edge`][rt] give the exact locals, target, argument and updated file. The jump has an occurrence in the original terminator. No scope or exactness premise is needed. |
| Can reconstruction change a path? (§§4.1, 4.3–4.4) | [`Registers.start_run`, `no_fault`, `independent`][rt] and [`Graph.start_run`][gt] match the file to every rooted, typed reconstruction of the same table, even with different kept sets. [Strict ancestors' registers survive each write][inv]. The compiler supplies the required derivation. |
| Where do the extra jumps come from? (§§2.8, 4.2) | [`bind_runs`, `collect_runs`, `strict_runs`, `normalize_runs`][sched] count transfers through shared ANF, movement of where-blocks and case splitting. [`Graph.compiled_run`][gt] uses the inherited erasure identity `SRgn.reg_blocksDer`. [`Source.dispatch_run`, `lexical_run`][st] match the original lexical compiler, captures and all. |
| Why does agreement on prefixes give a path? | [`Machine.path_iff`, `split_step`][adequate] follow a **fixed** stream of replies. A finite plan must finish and transfer before the next step. This avoids inferring a path from unrelated finite executions. |
| Which paths and effects agree? | [`Program.ordinary_infinite_iff`, `ordinary_segments_iff`, `ordinary_lift_calls`][api] preserve and reflect paths and lift any specified call sequence with its logs. [`Source.observed_eval`, `step_logs`, `history_cuts`][et] recover the original CPS evaluation and locate the logs on the graph path. |
| What if a primitive never replies? | [`Program.ordinary_query_iff`, `ordinary_external_iff`, `ordinary_may_diverge_iff`][api] match the reached query after exactly the same prefix. An additional predicate on the completed log and pending query specifies possible divergence inside a primitive. |

The [indexed flat λSSA results][flat] distinguish completed transfers
from divergence inside a primitive. Their padding theorem keeps the
old block numbers and appends unreachable code. Closure conversion
inserts **reachable** jumps and uses ordinary SSA's global names, so
its simulation uses Krishnaswami's `Ord.Prog`, `Iface.Der` and
`Flow.Rooted.sanc_ne` directly.

## Assumptions and limits

- The compiler accepts typed CPS with a finite code table and finite,
  possibly recursive captures. Effects can have zero, one or infinitely
  many replies. No determinism, finite branching, fairness or termination
  assumption on those effects is needed. The proofs use classical choice
  for paths and do not decide divergence.
- `Forever` concerns completed internal transfers. With an empty reply
  set, execution at that invocation is blocked. Whether a primitive can
  diverge is **independent information**. `External prim` uses the same
  supplied predicate on both sides. A primitive may both return and
  diverge on different executions. No semantics for its internal actions
  or implicit mutable state is inferred from the reply relation.
- These are operational results for the concrete compiler and runtime.
  Equality of relational result sets alone cannot yield them. No general
  trace invariance under the SSA equational theory is assumed.

## Reproduce

Build the [examples][examples] and [axiom audit][audit], then run the
client using only public imports.

```bash
set -eu
lake --wfail build +Silmaril.Proofs.SSA.SSAClosurePaths.Axioms
tmp=$(mktemp -d)
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' \
  docs/projects/compilers/ssa-closure-paths.md > "$tmp/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$tmp/Client.lean"
```

```lean
module

import Silmaril.SSA.SSAClosurePaths.Thms
import Silmaril.SSA.SSAClosurePaths.Examples.Thms

open SSA SSA.Closure SSA.Closure.Paths

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T}
    (P : Program M Γ R) (I : Runtime M) (γ : I.ctx Γ)

example : (Registers.machine I P.ordinary).Forever (Registers.start I _ γ) ↔ P.Infinite I γ :=
  P.ordinary_infinite_iff I γ

-- Specify responses per CPS activation without specifying the compiler's jumps.
example {x es} (h : Source.Calls I P γ x es) :
    ∃ t, (Registers.machine I P.ordinary).Path (Registers.start I _ γ) t ∧
      ∃ c : Nat → Nat, ∀ n, 2*n ≤ c n ∧ c n ≤ n * Source.budget P ∧
        history t (c n) = (List.range n).flatMap es := by
  obtain ⟨t, hp, hs⟩ := P.ordinary_lift_calls I γ h
  obtain ⟨c, _, hc⟩ := Source.history_cuts I P γ hs
  exact ⟨t, hp, c, fun n => (hc n).2.2⟩

open SSA.Closure.Paths.Examples

-- A real loop attains the six-action bound and performs two effects in order.
example : (Registers.machine (runtime true) (spin true).ordinary).Path
    (Registers.start (runtime true) _ ()) ordered ∧
    history ordered 5 = [first true, second] ∧ period.length = Source.budget (spin true) :=
  ⟨ordered_run, ordered_effects, period_bound⟩

-- Disabling the second reply leaves a reached invocation but no infinite path.
example : (Registers.machine (runtime false) (spin true).ordinary).Reaches
    (Registers.start (runtime false) _ ()) (beforeSecond false) (.ask ⟨true, ()⟩) ∧
    ¬ (Registers.machine (runtime false) (spin true).ordinary).Forever
      (Registers.start (runtime false) _ ()) :=
  ⟨pending false, blocked⟩
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[closure]: ssa-closure.md
[flat]: indexed-lambda-ssa-flat-infinite.md
[api]: ../../../Silmaril/SSA/SSAClosurePaths/Thms.lean
[regs]: ../../../Silmaril/SSA/SSAClosurePaths/Registers/Defs.lean
[rt]: ../../../Silmaril/SSA/SSAClosurePaths/Registers/Thms.lean
[inv]: ../../../Silmaril/Proofs/SSA/SSAClosurePaths/File.lean
[gt]: ../../../Silmaril/SSA/SSAClosurePaths/Graph/Thms.lean
[inf]: ../../../Silmaril/SSA/SSAClosurePaths/Infinite/Defs.lean
[adequate]: ../../../Silmaril/SSA/SSAClosurePaths/Infinite/Thms.lean
[effects]: ../../../Silmaril/SSA/SSAClosurePaths/Effects/Defs.lean
[et]: ../../../Silmaril/SSA/SSAClosurePaths/Effects/Thms.lean
[source]: ../../../Silmaril/SSA/SSAClosurePaths/Source/Defs.lean
[st]: ../../../Silmaril/SSA/SSAClosurePaths/Source/Thms.lean
[cost]: ../../../Silmaril/SSA/SSAClosurePaths/Progress/Defs.lean
[sched]: ../../../Silmaril/SSA/SSAClosurePaths/Schedule/Thms.lean
[finite]: ../../../Silmaril/SSA/SSAClosurePaths/Finite/Defs.lean
[examples]: ../../../Silmaril/SSA/SSAClosurePaths/Examples/Thms.lean
[audit]: ../../../Silmaril/Proofs/SSA/SSAClosurePaths/Axioms.lean
