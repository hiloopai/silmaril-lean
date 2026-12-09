# Running Maurer words in Silmaril

A word is a list of instructions executed from left to right. For a
four-tuple computer the instructions are operations. For a six-tuple machine
they are action names. A name selects both an operation and a cell to read
**after** that operation. A negative reply is an ordinary Boolean value.
Words here have no branching or loops.

The machine conventions follow Bergstra and Middelburg,
[*On the Operating Unit Size of Load/Store Architectures*, §3](https://arxiv.org/pdf/0711.0838v2).
See the [core guide](maurer-machines.md) and [bibliography](../references.bib)
for the two conventions and source hashes. Input-dependent undefined behavior
(UB), its refinement order and the finite-word bridges below are library
constructions. They do not model the paper's recursive threads or identify
nonconvergence with an undefined instruction.

## Choose what to observe

Import [Machines.Thms](../Silmaril/Semantics/MaurerSemantics/Machines/Thms.lean)
for both machine forms. Pass the same model to `program`, `rules`, `denote`
or `lts`. In the table, `s` is an admissible state.

| Input | Model | Initial state | Successful result |
|---|---|---|---|
| Total computer `C` | `MaurerWP.total C.step` | `s` | `C.run w s` |
| Total machine `T` | `MaurerWP.total T.step` | `s` | `T.run w s` |
| Total machine with replies | `totalReplies T` | `(s, [])` | `(T.run w s, T.replies w s)` |
| Partial computer or machine `H` | `H.step` | `s` | `t` when `H.run w s = some t` |
| Partial machine with replies | `withReplies H` | `(s, [])` | Final state and chronological reply list |

Use `withRepliesDecide H` to compute when base equality is decidable and the
step is executable. It equals `withReplies H`. The log is auxiliary state.
`run_withReplies` accepts any initial log, so a suffix extends the prefix's
log. If the suffix reaches UB, there is no completed result or reply list.
The successful prefix still appears in the transition system.

## Try a run

The [checked example](../Silmaril/Proofs/Semantics/MaurerSemantics/Checks.lean)
builds a one-cell computer and gives its clear operation two action names.
Starting with the bit set, the first clear writes and replies `false`.
A second clear, even through the other name, is undefined. Exploration at
depth one shows the remaining instruction and the log `[false]`. At depth
two there is no successor. The example proves the corresponding operational,
SOS and denotational claims for both words.

Here is the same step on plain Booleans, followed by proofs that work for
arbitrary total computers and machines. Save this as `/tmp/Words.lean`.

```lean
module
import Silmaril.Semantics.MaurerSemantics.Machines.Thms

open Silmaril.Semantics MaurerSemantics MaurerWP

private def clear : Model Unit Bool := fun _ b => if b then some false else none

example : (program clear).May ([()], true) (.returned false) :=
  (returns_iff ..).mpr rfl

example : SOS.Derives (rules clear) (([(), ()], true), none) :=
  (derives_iff ..).mpr rfl

example : denote clear [(), ()] true = ⊤ :=
  (denote_ub ..).mpr ((ub_iff ..).mpr rfl)

example (C : MaurerMachine.Computer) (w : List C.Op) (s : C.State) :
    SOS.Derives (rules (total C.step)) ((w, s), some (C.run w s)) := by simp

example (T : MaurerMachine.Machine) (w : List T.A) (s : T.State) :
    (program (totalReplies T)).May (w, (s, [])) (.returned (T.run w s, T.replies w s)) := by
  simp
```

From the repository root, use the pinned toolchain and Lake manifest.

```sh
lake build --wfail +Silmaril.Semantics.MaurerSemantics.Audits
lake env lean -DwarningAsError=true /tmp/Words.lean
lake env leanchecker --fresh Silmaril.Semantics.MaurerSemantics.Audits
```

The audit imports the regressions and checks transitive axiom dependencies
of declarations in the topic's headers and proof modules.

## What the bridges prove

The [definitions](../Silmaril/Semantics/MaurerSemantics/Defs.lean) instantiate
the existing frameworks from the primitive partial step. The
[word theorems](../Silmaril/Semantics/MaurerSemantics/Thms.lean) relate them
to `MaurerWP.run m w s`.

| Framework | `some t` | `none` |
|---|---|---|
| [Operational.HasOpSem](../Silmaril/Semantics/Operational/Policy/Defs.lean) | `returns_iff` gives a return of `t` | `ub_iff` gives reachable UB |
| [SOS.Derives](../Silmaril/Semantics/SOS/Defs.lean) | `derives_return` gives a successful judgment | `derives_ub` gives an explicit UB judgment |
| [Catastrophic](../Silmaril/Semantics/Relational/UB/Bind/Defs.lean) | `denote_return` gives the defined singleton `pure t` | `denote_ub` gives top |

- **Prefixes.** `mTr_iff` and `execution_iff` characterize a path labelled
  `p` from `(w, s)` to `(q, t)` by `w = p ++ q` and successful execution of
  `p` to `t`. `explore_iff` adds the exact depth `p.length`. The
  [enumerator](../Silmaril/Semantics/Operational/Execution.lean) needs no
  finite alphabet. `first_undefined` locates a failing instruction after a
  successful prefix. Empty words return immediately. Steps are deterministic,
  with no trap, unclassified stuck state or infinite execution.
- **Composition.** `returns_append`, `ub_append`, `derives_append` and
  `denote_append` split concatenation at the intermediate state. UB in the
  prefix aborts the word. The SOS rules use only empty-word and undefined-head
  facts and a defined-head rule with one tail premise. Soundness uses the
  library's least rule closure. The denotation sequences with catastrophic bind.
- **Names.** `op_equivalent`, `op_derives` and `op_denote` compare the
  action word with `w.map H.op` on state observations. `op_projection` and
  `replies_projection` support [execution readback](../Silmaril/Semantics/Operational/Projection/Thms.lean)
  from a chosen initial configuration. Names sharing an operation can read
  different reply cells, so erasing names need not preserve replies.
- **Refinement.** `safeRefines_iff` and `submodel_iff_le` identify
  `Submodel spec impl` with operational safe refinement and pointwise
  `denote impl ≤ denote spec`. An implementation may define a previously
  undefined step. `replies_safeRefines_iff` preserves and reflects this order
  on named actions when the interpretation is fixed. The unconditional
  `HasOpSem.Refines` also requires behavior inclusion on unsafe inputs.
  Here that forces equality of the two word results (`refines_iff`).
- **Preconditions.** `wp_operational` requires safety and the postcondition
  on every return. Both [catastrophic predicate transformers](../Silmaril/Semantics/Relational/UB/WP/Defs.lean)
  agree with strict `MaurerWP.wp` here by `wp_iff` and `nonemptyWp_iff`.
  The only defined denotations are singletons, so empty-set vacuity cannot arise.
