# Named cyclic λRTL through positional λSSA to Forsp

For a graph that elaborates, every finite successful Forsp run corresponds
to a finite mutable λRTL path **with the same external exit position,
payload and final primitive state**. Every such path has a Forsp run.
The middle language is the actual positional Isotope region produced by
[cyclic normalization](../../../../docs/projects/compilers/rtl-ssa-positional.md).

## Compilation and calling convention

[`compile?`](Defs.lean) versions the mutable graph, elaborates the named
SSA table and emits balanced Forsp code. A failed elaboration yields
`none`, even if the offending block is unreachable. The operational
theorems require no typing, termination or determinism. The supplied
positional slots must agree with the initial mutable store at the declared
capture names.

The caller supplies one boxed [capture record](../../../SSA/Isotope/Bridge/NamedFlat/Capture/Defs.lean).
The empty record is unit. Each new slot pairs the previous record with
the new field on the right. The positional decoder binds the fields and
renames the region's variables accordingly. The same program and primitive
specification serve every input.

On success the machine restores the library environment and replaces
the record by a boxed `inr^k (inl payload)` above the original stack
suffix. The state in the store is the primitive world. The compiler
handles writes and back edges through lexical bindings and block arguments.
A continuation gets the tagged value and the new state. A
[port router](../Ports/Defs.lean) uses the tag to select a handler and
binds the unwrapped payload at index zero. A second normalized entry
expects a record, so chaining two such entries requires a handler that
supplies the appropriate record.

| [Operational theorem](Thms.lean) | What it compares |
| --- | --- |
| `positional_iff` | All successful final stores and inductive evaluation of the open positional region |
| `compiled_iff`, `boxed_iff`, `runs_iff` | Native λRTL finite paths and successful Forsp denotations or counted runs |
| `itree_iff` | Successful returns of the unbounded Forsp interaction tree |
| `seq_iff` | All successes after appending any balanced Forsp continuation |

The proof combines the [entry compiler's reflection theorem](../Thms.lean)
with [native path adequacy](../../../SSA/Isotope/Bridge/NamedFlat/Normalization/Operational/Thms.lean).
The [decoder proof](../../../Proofs/Calculi/ForspControlCategory/Normalized/Packet.lean)
shows that each renamed field recovers its supplied value. Path adequacy
at both agreeing environments makes out-of-scope slots irrelevant.
[Transport of evaluation](../../../Proofs/Calculi/ForspControlCategory/Normalized/Encoding.lean)
covers the recursive block-following judgment in both directions.

## Models and satisfaction

The [typed translation](Institution/Defs.lean) takes an existing
`Entry.RTL` certificate. It fixes distinct capture names, their types,
the ordered exits, the actual elaboration and a checked internal typing
profile. `accepted` identifies the compiled program with the result of
the executable optional compiler. The following assumptions specify the
model comparison.

- A normalization model supplies primitives compatible with their typed
  signatures, including purity for bottom effects. In the stateful powerset
  model a call may have zero, one or many replies.
- `Encoding` gives bijections from source atoms, state and opcodes to
  small machine carriers. `Encoding.identity` works for small types.
  The compiler itself only needs the opcode function.
- The Forsp specification must satisfy [`Exact`](../Defs.lean) for the
  transported transitions. It may add faults but no extra successful
  replies. `spec_exact` supplies a canonical specification.
- The shared Forsp institution observes every legal input record and
  initial state. It tests for a tagged successful output and its state.
  The view is independent of the two programs in a sentence.

[`sat_eq` and `sat_le`](Institution/Thms.lean) give the satisfaction
condition for equations and inclusion in the existing λRTL finite-path
institution. `sat_arrow` identifies equations with equality of the
native typed Kleisli arrows. `translate_map` and `behavior_reduct`
handle commuting opcode interpretations, including many-to-one public
maps. `class_eq_iff` shows that agreement in all canonical target models
is exactly equality of the source observation classes. These results
translate admitted representatives and their observations. They do not
give an inverse on arbitrary Forsp syntax.

[Effectful comparisons](Effects/Thms.lean) include primitive-level paths
and ordered logs. More generally, `embedded_runs` and `sat_embedded`
require a lawful Elgot monad with absorbing failure and a faithful
interpretation in stateful powersets preserving pure, bind and iteration.
Only the primitive layer is mapped. Faithfulness recovers equality of
the arrows in the original monad.

For two admitted graphs, [`sat_paths`](Effects/Thms.lean) connects three
equivalent statements in a fixed stateful powerset model.

1. The Forsp model satisfies the equation between the compiled programs.
2. The typed Kleisli arrows of their actual normalized Isotope tables are equal.
3. At every typed input and initial state, the mutable primitive paths
   produce the same set of exit positions, payloads and final states.

The second equivalence is
[`TraceAdequacy.arrow_eq_iff_paths`](../../../SSA/Isotope/Bridge/NamedFlat/TraceAdequacy/Institution/Thms.lean).
`sat_embedded_paths` uses the same arrows to compare equations with any
faithful primitive trace view of an embeddable model. The view can retain
ordered logs. Equality concerns the observed outcomes of the paths.

## Observation limits

Exit positions use first-match lookup. Duplicate exit names cannot be
distinguished by their later positions. The final register file is hidden
unless its fields are returned explicitly. The [register-effect compiler](../RTL/Thms.lean)
has a separate result retaining that file. The finite-success view
identifies a blocked computation with a silent infinite loop when neither
can return. It does not compare faults, execution costs or whole trees.

## Checks

The [checked poll](Examples/Thms.lean) can overwrite its bit and take
arbitrarily many back edges. The same code distinguishes a silent loop
in the counter model, satisfies the equation in the blocked model, and
in the logging model accepts exactly a sequence of back edges followed
by one stop. Reversing a back edge and a stop is impossible.
`replacement_words` proves that any admitted replacement satisfying the
Forsp equation in this model has exactly the same
[mutable return and log language](../../../SSA/Isotope/Bridge/NamedFlat/TraceAdequacy/Examples/Thms.lean)
at the given initial input.

```sh
lake build --wfail +Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Examples.Thms +Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Thms
make check CHECK_TARGETS='+Silmaril.Calculi.ForspControlCategory.Normalized.Examples.Thms +Silmaril.Calculi.ForspControlCategory.Examples.Thms +Silmaril.Calculi.ForspControl.Examples +Silmaril.Calculi.ForspControl.RTL.Examples'
```
