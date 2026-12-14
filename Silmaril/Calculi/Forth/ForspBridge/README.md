# Effectful Forth in Forsp

The [Forth](../../../../docs/projects/forth/README.md) word in
[Examples](Examples.lean) asks for a flag, then calls itself or stops.
The same compiled [Forsp](../../../../docs/projects/forsp/README.md)
program works with a countdown, a primitive that changes the stack and
world before failing, or a relation offering no replies.

## Run the example

```sh
lake build --wfail +Silmaril.Calculi.Forth.ForspBridge.Examples
lake env leanchecker --fresh Silmaril.Calculi.Forth.ForspBridge.Examples
```

Save this as `/tmp/ForthBridge.lean` and run
`lake env lean -DwarningAsError=true /tmp/ForthBridge.lean`.

```lean
module
meta import Silmaril.Calculi.Forth.ForspBridge.Examples
open Silmaril.Calculi.Forth.ForspBridge.Examples

#eval probe count (start 3)
#eval probe refuse (start 3)
#eval probe count (.start [.branch "choose" "stop"] [] 1)
```

The countdown returns `[7, 9]` in world 0. Refusal returns an invalid
operand fault with `[42]` in world 4. The branch without a flag returns
underflow with an empty stack in world 1. These probes have a budget of
100 Forsp steps. The tree and operational theorems are unbounded.

## Calling convention

[Defs](Defs.lean) uses the existing [embedding](../Embedding/Defs.lean)
for code, frames, dictionary entries and administrative primitives.
A target `T` determines the flag test and a finite, first-binding-wins
dictionary. Calls can be recursive. Names must have decidable equality.
The world, cells and user primitive indices are arbitrary types.

`forward T h` uses the original enter, force and choose operations and
replaces the pure user operation with `h`. At a user request it unwraps
the data cells and supplies the world. Each reply installs a new stack
and world, even on failure. The handler never executes a dictionary
body. `forward_pure` recovers the original lifted handler on all inputs.

`Represents` describes the **whole** raw host exit. The environment is
the compiled dictionary with the helper bindings. Missing words produce
an unbound name. On branch underflow the host still has two closures
for the alternatives. Decoding discards these temporary blocks in that
case. The relation retains their exact bodies and captured environments.

## What is preserved?

- [`denote_bind`](Thms.lean) relates any lawful complete Elgot
  interpretation of the two machines. Effectful final observations need
  only agree on represented exits. `map_forward` commutes with a change
  of effect interpretation.
- `hide_tree` folds the actual open Forsp tree, resolving helper requests
  and forwarding each user request to the Forth event with its full store.
  Decoding the exits gives precisely `some` mapped over the open Forth
  tree. Thus malformed exits are unreachable. `compiledTree_eq` removes
  the wrapper and gives equality of whole weak trees.
- [`exec_iff` and `reflects`](Relational/Thms.lean) compare independent
  [Forth](../Effects/Spec.lean) and [Forsp](../../Forsp/Spec.lean) finite
  runs under arbitrary reply relations. Every raw terminal host run is
  represented. `compiled_mayBlock_iff` and `compiled_mayDiverge_iff`
  characterize possible blocking and infinite paths in the interpreted
  tree.

The [proof](../../../Proofs/Calculi/Forth/ForspBridge/Words.lean)
partitions Forsp execution at emitted word boundaries. The grouped loop
commutes with a Forth step on encoded states. Elgot uniformity and
naturality lift this comparison through recursion. It requires no
termination or branching bound. Weak trees erase finite silent delays.
Raw host and guest events and step counts differ. The divergence
equivalence concerns the interpreted tree and existential paths.

## Programs and institutions

[`compiler X`](Category/Thms.lean) is a faithful functor from
`Forth.Institution.Programs X` to the Forsp program category. Its
arrows are balanced programs with body **equal to** `Embedding.encode`
of the word list. Concatenation is composition. Faithfulness is about
syntax. Two different arrows can have the same observed behavior.

The functor commutes with renaming. [Vocabularies](Category/Defs.lean)
require injective maps of dictionary names because Forsp symbol maps
must preserve and reflect equality. Literal and opcode maps are
arbitrary. The four reserved symbols remain separate from user names.

A [paired model](Institution/Defs.lean) realizes public names in a
concrete Forth system and supplies a target whose dictionary and flag
test agree with that system. It may use private words. Its host is an
ordinary `ForspCategory.Model` with the `view` above. The
[bridge institution](Institution/Thms.lean) uses all balanced Forsp
equations and refinements over such models. Two institution morphisms
connect it to the existing institutions.

```text
Forth.Institution.finiteInstitution ← toForth — institution — toForsp → ForspCategory.institution
```

Models travel along the arrows. Sentences travel back. `toForth`
compiles the two sides of a Forth sentence, and `toForsp` keeps the
Forsp sentence. `Model.satisfaction` preserves and reflects finite
equations and inclusions. `Model.host_reduct` commutes with changing
the public names. The span limits the comparison to the stated calling
convention. Other Forsp models can interpret the helpers differently.

The [Kleisli comparison](Institution/Kleisli.lean) acts on the actual
semantic functors. On represented inputs, including an incoming fault,
`Model.elgot_arrow` gives equality after decoding for every lawful
complete Elgot handler. `Model.open_arrow` folds the original open
Forsp arrow and recovers the open Forth arrow.

[Open satisfaction](Institution/Open.lean) characterizes Forth equations
by equality of these interpreted Forsp arrows and refinements by trace
inclusion. The path institution agrees on possible return, blocking
and divergence. This comparison is at the guest interface. It does
not identify the raw Forsp traces with Forth traces.

[Examples](Institution/Examples.lean) prove that two missing names
give equal observed results even though their raw host faults identify
different names. A missing call does not refine the empty program.
Inlining the recursive countdown word once preserves the whole
interpreted Forsp arrow for every input and all primitive replies.
The polling model flips two addresses and identifies two public opcodes.
From one input its compiled word may return, fault, block or diverge.
`poll_paths` proves all four possibilities for the same specification.

```sh
lake build --wfail +Silmaril.Calculi.Forth.ForspBridge.Institution.Examples
lake env leanchecker --fresh Silmaril.Calculi.Forth.ForspBridge.Institution.Examples
```

## Choosing what to observe

An application can compare only selected finite executions. For example,
Forth's `stackOnly` compares the input stack and the resulting stack or
fault tag. It hides the worlds and the stack at failure.

[`Model.projectHost`](Views/Defs.lean) applies a relation `v` from
full input/reply pairs to observation labels. A function `pack`
places each label in the input/output pair used by a Forsp model. For
a small label type, `fun z => ((), z)` always works. The relation may
drop executions, merge them or give one execution multiple labels.

- [`projected_behavior`](Views/Thms.lean) gives the exact image under
  `pack` of the Forth observations selected by `finite.project v`.
  If `pack` is injective, `projected_sat_iff` preserves and reflects
  equations and refinements **at that view**. The
  [projected span](Views/Institution.lean) uses the same syntax and
  model reducts as the full span.
- `stack_sat_iff` specializes to `stackOnly`. For a legacy model
  with a matching dictionary, `ofLegacy_spec` identifies the original
  executable Forsp handler and `legacy_sat_iff` recovers satisfaction
  defined by Forth's original `Eval`.
- [`stackOnly_loses_fault_stack`](Institution/Examples.lean) compares
  `absent` with `9 absent` when the word is missing. Both give the
  same fault tag. Only the second leaves the additional 9 on the
  stack. The projected equation holds, while the full equation fails.
