# Typed Hoare logic

Use `PartialCorrectness logic pre prog post` for the semantic judgment.
`TotalCorrectness` additionally requires `logic.must pre prog`. Each
model specifies the safety and progress obligations behind those words.
The [core][core] depends only on order theory. Its namespace is
`Silmaril.Logic.Hoare.Typed`.

For a complete fork/join proof under two schedulers, see
[typed Hoare judgments for SSA and CSL][ssa].
For callable code, see [function contracts and calling conventions][fn].
To interpret a single compiled function directly, see [program selection and simulation][impl].

## Choose the program and the logic

* `Program.of Code` accepts any family `Code : Input → Output → Type _`.
  A `HoareLogic P` provides `Pre i` and `Post i o` with preorders for
  entailment. This allows posts to mention immutable inputs. The input
  and output indices, code, preconditions and postconditions each have
  their own universe.
* Pass a logic value explicitly, or register `HasHoareLogic P key` and
  use `logicFor P key`. The key can itself be a model. Use a reducible
  registration for downstream instance search. Different keys can
  interpret the same syntax.
* For an unindexed type use `Program.plain Prog`. The abbreviations in
  `Plain` supply the two unit indices. For example,
  `Plain.TotalCorrectness (Plain.logicFor Prog model) pre prog post`
  takes a value of the original type `Prog`.
* `ProofSystem L` stores two derivability predicates. A separate
  `Sound D` witness maps derivations to validity. Neither validity
  nor the existence of a weakest precondition implies a derivation.
  The [PDL Hoare institution][pdl] still interprets named commands
  by their finite return relations.

## Weakest preconditions

The independent classes `WLP L` and `WP L` allow the assertion language
to represent either, both or neither transformer. The [theorems][laws]
apply when the relevant witnesses are available.

| Theorem | Meaning |
|---|---|
| `partial_iff_le_wlp`, `total_iff_le_wp` | A precondition suffices exactly when it entails the corresponding weakest precondition. |
| `le_wp_iff`, `wp_le_wlp` | Total correctness adds the must obligation. WP entails WLP. |
| `wlp_le_wp_iff` | The converse holds exactly when must holds on WLP. |
| `wp_glb` | Under `PostMono`, WP at a post is the meet of WLP there and WP at any weaker post, including truth where available. |
| `wlp_unique`, `wp_unique` | Representatives are unique up to mutual entailment. |
| `ProofSystem.le_wlp`, `ProofSystem.le_wp` | A sound derivation entails the corresponding semantic precondition. |

[Pointwise][point] supplies both transformers when every predicate on
the initial state is available. The state may be an owned resource.
Checking frames, permitted interference and name binding belongs to
the model. Weakening of posts is a separate capability because such
models can require support conditions. This interface does not assert
that a particular assertion syntax can express every predicate.

## Maximal runs

The [operational adapter][runs] reuses [`HasRuns`][maximal].
Partial correctness requires an entry, no reachable undefined behavior,
no maximal terminal trap, and the postcondition on every maximal return.
Blocking, getting stuck and divergence are excluded by total correctness.
`Runs.mem_wp` proves that every maximal execution must then return
successfully. No scheduler fairness is assumed.

`Runs.total_may` extracts an actual successful run. The converse fails
even given partial correctness. In `Runs.choice`, a single initial state
can return or silently loop forever. `Runs.may_partial_not_total` proves
all three facts about this machine.

## Try the API

See the [public clients][examples]. Save the following as `Client.lean`.

```lean
import Silmaril.Logic.Hoare.Typed.Runs.Thms
open Silmaril.Logic.Hoare.Typed

example {P : Program} (L : HoareLogic P) [WP L] [WLP L]
    {i o} (c : P.Code i o) (q : L.Post i o) :
    wp L c q ≤ wlp L c q := wp_le_wlp

example : ¬ Plain.TotalCorrectness (Plain.logicFor Unit Runs.choice)
    Set.univ () Set.univ := Runs.may_partial_not_total.2.2

#print axioms Runs.mem_wp
#print axioms Runs.may_partial_not_total
```

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Hoare.Typed.Examples"
lake env leanchecker --fresh Silmaril.Logic.Hoare.Typed.Examples
lake env lean -DwarningAsError=true Client.lean
```

This generic library is new Silmaril work. [Neel Krishnaswami][notice]
authored the SSA calculi and soundness proofs used in the SSA applications.

[ssa]: hoare-instances.md
[fn]: functions.md
[impl]: hoare-implementations.md
[core]: ../../Silmaril/Logic/Hoare/Typed/Defs.lean
[laws]: ../../Silmaril/Logic/Hoare/Typed/Thms.lean
[pdl]: ../../Silmaril/Logic/Hoare/Defs.lean
[point]: ../../Silmaril/Logic/Hoare/Typed/Pointwise/Thms.lean
[runs]: ../../Silmaril/Logic/Hoare/Typed/Runs/Thms.lean
[maximal]: ../../Silmaril/Semantics/Operational/Maximal/Defs.lean
[examples]: ../../Silmaril/Logic/Hoare/Typed/Examples.lean
[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
