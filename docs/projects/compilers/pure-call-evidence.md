# Positive evidence for typed calls

A binding fixes the covered pure symbols and their input and output types.
It also fixes the distinct open `malloc` and `free` roles. The binding uses
`StateOps.Operation` for the ABI, contract ID, effects and capability.
Pure symbols have empty effect rows and both open roles have nonempty effect
rows, so a pure fact cannot refer to either role. Symbol distinctness is
about names. Linking adapters whose semantics depend on address or storage
separation must establish nonaliasing in their own model.

Within a binding, tables of typed input/output pairs are ordered by inclusion.
`Binding.graph` turns pointwise function denotations at known symbols into such
a table. `Binding.graph_agrees_iff` characterizes agreement with a fixed
interpretation as pointwise equality on those symbols. Arbitrary unions of
tables agreeing with the same interpretation still agree. A union of
independently chosen graphs can instead contain two replies to the same
symbol and input, which defeats functionality and agreement with a single
interpretation.

## Execution and order laws

`FiniteDerivations.supports` relates a syntax/input, observation and finite
list of required positive facts. `accepts` existentially quantifies over
those lists and checks inclusion in the supplied table. The acyclic
`Program` fragment instantiates this interface through `Supports`. A pure call
takes a typed fact from the table. An open call takes a typed reply from the
fixed external relation for its role. The observation is the returned value.

| Operation on evidence | Law on accepted observations |
| --- | --- |
| Extension | Inclusion, witnessed by the same derivation |
| Nonempty directed join | Equality, because one source contains all finitely many premises |
| Arbitrary indexed join | Equality if each enabled support already fits in one source, including any empty support |
| Nonempty indexed meet | Equality if the input and observation determine the support list, for example by retaining the list in the observation |

The empty table can still admit a return with no call, and the table of all
facts still admits only outcomes allowed by the program and open replies.

The word examples witness failure of binary join and meet preservation. A
program calling `inc` at 3 and 4 needs one fact from each singleton table
to return 5. For the meet, an open allocation reply selects one of the two
arguments. Either path can return 7, but the intersection of the tables
contains neither premise. Both examples use pairs from the graph of the
same increment function.

`execute_soundOn` uses the profiled `TranslationCeiling.SoundOn` relation.
The reference interpreter computes pure results from a fixed interpretation
and uses the same open replies. Every accepted execution in the profile is a
reference execution when all supplied facts agree. This order adds positive
witnesses. If a table instead lists possible behaviors, adding one can remove
an input from the universal acceptance set, as in
`Accept.acceptsAll_of_le`.

## Adapting another semantics

A word semantics can supply `FiniteDerivations.supports` by collecting
the pure-call facts from each finite derivation. A comparison by semantic
bounds can use the resulting `SetRel` with `TranslationCeiling.SoundOn`.
The adapter must prove that its recorded premises suffice for its concrete
execution. Both uses share the finite-premise interface.

`Reindexing` supplies a symbol equivalence, typed input/output equivalences,
preservation of covered symbols and role assignments, and equality of the
active operations' metadata after renaming. `execute_reindex_iff` compares
two already-related program/observation pairs when their supports are
equivariant under the induced fact map. The premise covers open replies on
those paths as well as syntax and result projection. The checked negative
rules out a change to the allocation contract ID. This fragment covers
finite acyclic calls with abstract, stateless reply relations.

## Checks

```sh
target=+Silmaril.Proofs.Semantics.PureCallEvidence.Examples
lake build --wfail "$target"
make check CHECK_TARGETS="$target"
for module in Silmaril.Semantics.PureCallEvidence.Defs \
              Silmaril.Proofs.Semantics.PureCallEvidence.Laws \
              Silmaril.Semantics.PureCallEvidence.Thms \
              Silmaril.Proofs.Semantics.PureCallEvidence.Examples; do
  SILMARIL_REPLAY_MODULE="$module" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```

[Definitions](../../../Silmaril/Semantics/PureCallEvidence/Defs.lean) ·
[Theorems](../../../Silmaril/Semantics/PureCallEvidence/Thms.lean) ·
[Word fixtures](../../../Silmaril/Proofs/Semantics/PureCallEvidence/Examples.lean) ·
[Typed operations](../databases/sqlite-state-operations.md) ·
[Profiled translation ceilings](module-translation.md#profiled-syntax-and-semantic-ceilings)
