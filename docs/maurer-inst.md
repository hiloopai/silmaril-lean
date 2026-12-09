# Specifying Maurer programs in a room

A [Maurer computer](maurer-machines.md) executes operations on memory. A named
machine executes actions and reads a Boolean reply after each step. Suppose a
bit is initially clear. Flipping twice restores it. Can we also guarantee the
two replies, in order, and rule out an undefined second flip?

In `Silmaril.Automata.MaurerInstitution`, a **room** supplies a language,
models and a satisfaction relation for one signature. The **institution**
organizes the rooms so that changing names in a specification agrees with
changing how the model interprets those names.

## Try the two flips

From the project root, build the
[example header](../Silmaril/Automata/MaurerInstitution/Examples/Thms.lean).

```sh
lake build --wfail +Silmaril.Automata.MaurerInstitution.Examples.Thms
```

Save the following as `/tmp/Flips.lean` and run
`lake env lean -DwarningAsError=true /tmp/Flips.lean`.

```lean
module

import Silmaril.Automata.MaurerInstitution.Examples.Thms

open Silmaril.Automata.MaurerInstitution
open Silmaril.Automata.MaurerInstitution.Examples
open Silmaril.Semantics.MaurerExamples

-- The precondition and postcondition both say that the cell is clear.
example : Sat (computer Bit.computer)
    (.triple (holds false) [Bit.operation .flip, Bit.operation .flip] (holds false)) :=
  operation_pair false

-- On the named machine, the replies must also be true, then false.
example : Sat (machine Bit.machine)
    (.exact (holds false) [.flip, .flip] [true, false] (holds false)) := by
  rw [machine_exact]
  rintro s rfl
  exact ⟨Bit.replies_flip_flip _, rfl⟩

-- Both buttons denote flip. The symbolic sentence uses each button once.
example : Sat panel roundTrip :=
  (sat_map_iff buttons (machine Bit.machine) roundTrip).mp action_pair

-- Disable operations whenever the cell is set. The second flip encounters UB.
example : ¬ Sat guardedPanel roundTrip := guarded_fails
```

The [panel definitions](../Silmaril/Automata/MaurerInstitution/Examples/Defs.lean)
use `Bool` separately for state names, buttons and predicate names.
`buttons` maps the two labels to one action, interprets a state name as a
concrete memory and interprets a predicate name as equality with that memory.
To specify another machine, start with its native signature `sigOf S L`,
whose predicates are functions `S → Prop`. Introduce a signature map into
`sigOf S L` when you want a smaller vocabulary.

## Choose the observation

| Interface | Total model | Partial model | Room and institution parameter |
| --- | --- | --- | --- |
| Four-tuple, operations | `computer C` | `partialComputer C` | `Unit`, one empty datum per successful step |
| Six-tuple, named actions | `machine H` | `partialMachine H` | `Bool`, one post-step reply per successful step |

For a model `M`, `Sat M (.check p w k q)` means that **every** state satisfying
`p` completes the finite word `w` with a trace accepted by `k` and a final
state satisfying `q`. The empty word returns the input and an empty trace.
`.triple p w q` accepts all traces. `.exact p w rs q` requires precisely
`rs`. If any allowed input hits undefined behavior (UB), the check fails.
An empty precondition admits no inputs and makes the check vacuously true.

[The word laws](../Silmaril/Automata/MaurerInstitution/Thms.lean) give
`sat_triple_iff` in terms of the [strict weakest precondition](projects/maurer-wp.md).
[The adapters](../Silmaril/Automata/MaurerInstitution/Bridge/Thms.lean) prove
that `partialMachine_success` agrees with both existing state and reply runs.
`partialComputer_ub` and `partialMachine_ub` preserve and reflect UB.
`machine_triple` and `partialMachine_triple` translate a state guarantee
along the action interpretation. Distinct actions can name one operation and
read different cells, so the translation erases reply information.

## Reuse a proof

* **Rename symbols.** For `f : A ⟶ B`, `sat_map_iff` says
  `Sat M (φ.map f) ↔ Sat (M.reduct f) φ`. The reduct keeps the state
  carrier. `Model.run_reduct` identifies the entire optional outcome, even
  on UB. The translations respect identity and composition.
* **Compose specifications.** `entails_exact_append` combines two exact
  triples with a matching intermediate predicate. The words and reply lists
  concatenate in the same order. This is a consequence in every model of
  the room, so the framework's `Corridor.entails_map` transports the rule.
* **Change observations.** A function `T → R` induces the comorphism
  `observations` from `institution R` to `institution T`. It applies the
  function to each reply before testing the list. For `Bool → Unit`,
  `forgetReplies_entails_iff` gives consequence in both directions because
  every state-only model admits a Boolean expansion.
* **Change machines.** `computer_triple_hom` and `machine_check_hom` pull
  target guarantees back along Maurer morphisms. They precompose predicates
  with the state map. The latter also preserves the trace test.
* **Vary a partial table.** `computer_triple_requests` and
  `machine_check_requests` turn a sentence into WP requests, one per admitted
  input. Among submodels of a fixed reference, `computer_check_iff` and
  `machine_check_iff` characterize all tables passing a check. The reference
  must pass and the table must retain every operation–state pair in the least
  model for those requests. Aliases share these pairs. The readout stays
  fixed, so adding a trace test can rule out the reference but cannot enlarge
  the least table of a feasible specification.

See the [reasoning header](../Silmaril/Automata/MaurerInstitution/Reasoning/Thms.lean)
for the precise hypotheses.

## Relation to the machine institution

The morphism `toLTS` forgets predicate symbols, maps models to graphs of
defined steps and embeds the [machine language](../Silmaril/Automata/Institution/Defs.lean)
by `Sen.lts`. Its reachability sentence restricts the *allowed labels* of a
path. A triple prescribes an *ordered word*. The examples `inverted_graph`
and `inverted_fails` show why the graph alone cannot determine exact replies.
A missing edge represents an undefined transition in these models. A negated
edge sentence can become false under refinement. `sat_check_mono` applies
only to strict checks.

The rooms use small types and discrete model categories, as in the machine
institution. Their general models are deterministic partial tables with a
readout, named states and predicate interpretations. Room consequence
quantifies over all such models. The Maurer adapters supply concrete instances
with admissible memories. No finiteness or decision procedure is assumed.
The [LogicGraph nodes](../Silmaril/LogicGraph/Nodes/Automata/Defs.lean) and
[edges](../Silmaril/LogicGraph/Edges/Automata/Defs.lean) register these families.

## Sources and checks

The interfaces follow Bergstra and Middelburg's
[four-tuple account, §2](https://pure.tue.nl/ws/files/1848736/200517.pdf)
and [six-tuple account, §3](https://arxiv.org/abs/0711.0838v2).
The [core guide](maurer-machines.md) discusses the source conventions.
The word logic and UB interpretation are library choices. The
[room](../Silmaril/Logic/Institution/Room.lean) and
[institution map](../Silmaril/Logic/Institution/Morphism.lean) headers cite
the definitions of semantic consequence, morphisms and comorphisms.

```sh
make check CHECK_TARGETS="+Silmaril.Automata.MaurerInstitution.Audits +Silmaril.LogicGraph.Edges.Automata.Defs"
lake env leanchecker --fresh Silmaril.Automata.MaurerInstitution.Audits
```
