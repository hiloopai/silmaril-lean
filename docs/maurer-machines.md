# Maurer computers and machines

Import [`Silmaril.Semantics.MaurerMachine`](../Silmaril/Semantics/MaurerMachine.lean)
for the core or use the smaller headers below. All names are in
`Silmaril.Semantics.MaurerMachine`. A computer describes what can be done to
memory. A machine additionally describes the instructions an environment can
issue and the replies it receives.

## Where to start

Use `import` with the module name below. Each name links to its public Lean entry point; the guide explains the hypotheses and gives examples.

| Topic and guide | Import | Use it for |
| --- | --- | --- |
| [Core machines](#sources-and-conventions) | [`Silmaril.Semantics.MaurerMachine`](../Silmaril/Semantics/MaurerMachine.lean) | The four- and six-tuples, memory regions, execution categories, forgetting and extension. |
| [Undefined behavior](projects/maurer-ub.md) | [`Silmaril.Semantics.MaurerUB`](../Silmaril/Semantics/MaurerUB.lean) | Partial operations, embeddings of total machines and refinement. |
| [Weakest preconditions](projects/maurer-wp.md) | [`Silmaril.Semantics.MaurerWP.Bridge.Thms`](../Silmaril/Semantics/MaurerWP/Bridge/Thms.lean); [`Silmaril.Semantics.MaurerWP.Partial.Thms`](../Silmaril/Semantics/MaurerWP/Partial/Thms.lean) | Strict WP and least sufficient submodels below a reference; total and partial machine interfaces, respectively. |
| [Worked examples](projects/maurer-examples.md) | [`Silmaril.Semantics.MaurerExamples.Thms`](../Silmaril/Semantics/MaurerExamples/Thms.lean) | Run the bit and register-bank machines and compare their execution categories. |
| [Finite control](projects/maurer-control.md) | [`Silmaril.Semantics.MaurerControl.Thms`](../Silmaril/Semantics/MaurerControl/Thms.lean) | Least operation tables for finite trees that branch on post-step replies. |
| [Rooms and institutions](maurer-inst.md) | [`Silmaril.Automata.MaurerInstitution.Reasoning.Thms`](../Silmaril/Automata/MaurerInstitution/Reasoning/Thms.lean) | Word satisfaction, observation maps, consequence and least sufficient models. |
| [Execution semantics](maurer-sem.md) | [`Silmaril.Semantics.MaurerSemantics.Machines.Thms`](../Silmaril/Semantics/MaurerSemantics/Machines/Thms.lean) | Relate word execution to operational, denotational and SOS observations, including UB. |
| [ISA bridges](maurer-isa.md) | [`Silmaril.Sim.MaurerISA.Aliases.Thms`](../Silmaril/Sim/MaurerISA/Aliases/Thms.lean); [`Silmaril.Sim.MaurerISA.X64.Thms`](../Silmaril/Sim/MaurerISA/X64/Thms.lean) | RV64 (including decoded aliases) and x86-64: decoded words, clock ticks and instruction fragments. |

## Sources and conventions

The model originates in W. D. Maurer's [1966 paper](https://doi.org/10.1145/321328.321334),
revised and expanded in [2006](https://doi.org/10.1016/j.scico.2005.09.001).
The precise definitions used here follow two full-text accounts by J. A.
Bergstra and C. A. Middelburg. [references.bib](../references.bib) records
the PDF hashes. The Eindhoven repository adds a dated cover sheet.

* [*Maurer Computers with Single-Thread Control*, report 05/17, §2,
  pp. 2–4](https://pure.tue.nl/ws/files/1848736/200517.pdf) calls the
  four-tuple $(M,B,S,I)$ a **computer** and the elements of $I$ instructions.
  We call this set $O$ and its members operations. The report allows an
  arbitrary memory set.
* [*On the Operating Unit Size of Load/Store Architectures*, v2, §§2–3,
  pp. 3–6](https://arxiv.org/pdf/0711.0838v2) calls the six-tuple
  $(M,B,S,O,A,\llbracket-\rrbracket)$ a **machine** and requires nonempty
  memory. Basic actions are the named instructions. The ambient action
  alphabet is arbitrary. We use the type of admitted names directly.

The categorical constructions below are library choices. The core treats
total operations and finite, straight-line words. Control flow, partiality,
undefined behavior and refinement require separate semantics.

## Admissible memory

In [`Defs`](../Silmaril/Semantics/MaurerMachine/Defs.lean), `Computer` bundles
the memory and base types, a set of functions $S\subseteq B^M$, and a set
$O\subseteq S^S$. The base has at least two elements. States and operations
are subtypes. Two operations that agree on every admissible state are equal
(`Computer.op_ext`). Neither $S$ nor $O$ is assumed inhabited.

The splice law permits independent choice at each address between two
admissible states. The subset on which the proposed state agrees with the
first one realizes the splice in the papers. Any two states
differ at finitely many addresses. This permits infinite memory and imposes
no uniform bound on the number of changes. Given a reference state,
`Computer.mem_iff` characterizes the admitted states by their pointwise
possible values and finite difference from the reference (§2, Proposition 1).

The [basic laws](../Silmaril/Semantics/MaurerMachine/Thms.lean) and
[composition laws](../Silmaril/Semantics/MaurerMachine/Regions/Thms.lean)
apply to arbitrary transformations of admissible states, including word
denotations, without requiring closure of $O$ under composition.

| Name | Meaning |
| --- | --- |
| `outputRegion`, `frame` | A cell outside the possible writes retains its value. |
| `support_subset_iff` | Single-cell sensitivity gives the least determining set for any observation. |
| `inputRegion_subset_iff`, `input_determines_output` | The input region determines values on the output region (§2, Theorem 1). |
| `inputRegion_comp`, `outputRegion_comp`, `commute` | Bounds for sequential composition and commutation under read/write independence (§2, parts of Theorem 2). |
| `Machine.reply_support` | If the reply cell lies outside the output region, the reply can depend on its old value. |

Finite variability and splicing justify passing from single-cell sensitivity
to agreement on an entire region. The proofs change one differing cell at a
time. The resulting regions need not themselves be finite.

For concrete calculations of these regions and examples of word execution,
see the [bit and register-bank tutorial](projects/maurer-examples.md).

## Execution and categories

In `Machine`, `interp` assigns a pair (operation, reply cell) to each name.
The embedding `encode` designates two distinct base values as false and true.
Every admissible state must have one of those values at each designated cell.
`reply_spec` reads the cell **after** the step. `replyDecide_eq` justifies
the executable readout when base equality is decidable.

Words run from left to right. `Machine.run_eq` identifies the final state with
execution of the projected operation word. `replies` records one Boolean per
instruction in order. Its append law starts the second word in the state
reached by the first. Operations are extensional: two members of $O$ cannot
have identical state transformations and still be distinct. Actions are names:
two distinct names may select the same operation, with different reply cells
or even the same reply cell. Such names remain distinct letters in action words.

The [category definitions](../Silmaril/Semantics/MaurerMachine/Category/Defs.lean)
give Mathlib categories on `Computer` and `Machine`. A computer morphism maps
states and operations and intertwines each step. A machine morphism also maps
names, respects operation selection and preserves observed replies. These
semantic morphisms need no address map and need not preserve literal cell
identities or memory layouts.

For a computer $C$, objects of `C.StateObj` are admissible states. An arrow
$s\to t$ is a word $w\in O^*$ with a proof that $C.run\ w\ s=t$. For a
machine $H$, `H.StateObj` uses $A^*$ and `H.computer.StateObj` uses $O^*$.
Identity is the empty word. Composition is concatenation. Parallel arrows
are equal exactly when their words are equal. Thus even an identity
operation gives a nonidentity one-letter loop.

The [functor laws](../Silmaril/Semantics/MaurerMachine/Category/Thms.lean)
bundle these assignments as `Computer.executions` and `Machine.executions`
into Mathlib's `Cat`. A morphism induces `Hom.stateFunctor` by mapping each
letter. `Machine.interpretation` is the natural transformation that projects
instruction words to operation words. Given a state, this projection is
faithful iff operation selection is injective and full iff it is surjective.
With no states both categorical conditions are vacuous.

## Comparing the two tuples

`Machine.forget` drops names, their interpretation and the Boolean convention.
There are three ways to go in the other direction.

| Construction | Hypothesis | Guarantee |
| --- | --- | --- |
| `silentSection` | Nonempty memory | Empty alphabet. A strict section of `Machine.forgetToMemory` on the full subcategory `WithMemory`. |
| `Computer.nameAll` | A chosen `BooleanCell` | One name per operation. Forgetting recovers the tuple and interpretation is the identity on word categories. |
| `Computer.extension` | Any computer | Add one read-only cell, name every transported operation and always reply false. Fully faithful semantic functor. |

The [extension criteria](../Silmaril/Semantics/MaurerMachine/Comparison/Thms.lean)
distinguish existence of an arbitrary alphabet, a nonempty alphabet and an
alphabet covering every operation. For coverage on unchanged memory, nonempty
memory is necessary, and a Boolean cell is necessary whenever $O$ is
nonempty. Choosing a cell in each computer gives no guarantee that arbitrary
computer morphisms will preserve the resulting replies.

[Padding](../Silmaril/Semantics/MaurerMachine/Padding/Thms.lean) uses
`Option C.M` as memory, retaining each address under `some`. The new address
`none` stores the encoding of false. `padState` and `padOp` are bijections.
`extensionForgetIso` recovers the computer up to natural isomorphism in the
semantic category. The memory has changed. Forgetting a general machine
loses the information about which names select each operation and what
they reply.

## Verification

From the repository root with the pinned toolchain and dependencies, run

```sh
lake build --wfail Silmaril.Semantics.MaurerMachine.Audits
lake env leanchecker --fresh Silmaril.Semantics.MaurerMachine.Audits
make check-source
```

The audit includes [regressions](../Silmaril/Proofs/Semantics/MaurerMachine/Checks.lean)
and rejects transitive axioms outside `propext`, `Classical.choice` and
`Quot.sound`. Use `make check` for the whole library and its executable tests.
