# Bounded Core Boolean let prefixes

`CoreBoolSpine.Effectful.lower` admits an effectful Boolean let prefix ending
in one conditional. Each arm must be pure or a single supported load, store,
or fence. The `view` keeps the source paths of both arms and projects the
prefix and condition to a pure Boolean let spine. `CoreBoolSpine.admit`
checks that projection and derives only its free keys, subject to the
caller's allowlist. The pre-execution generator supplies the usual ID
uniqueness check.

`plan_of_lower` ties the returned plan to admission and to both checked source
arm paths. For every action ID and valuation, `concrete_active_iff` relates
activation to local evaluation of the erased guard projection and selection
of an action at that source path. Its concrete premise supplies Boolean
values at the generated keys; no agreement with compiled local bindings or
assumption about action activation is needed.

`script`, `sat_iff`, and `decode_of_holds` search the generated Boolean carrier
exhaustively, using the original base and pinned ordinary RC11 checks, and
decode selectors and clocks from the same satisfying model. `decode_concrete`
combines this with concrete guard-path correspondence at the very valuation
chosen by decoding. Leaf action IDs
and labels, dependency candidates, and SMT metadata (event classifications,
location and value facts, and diagnostic inputs) remain caller inputs. Arm
syntax is checked, but its operands and concrete memory effects are not
evaluated. The result is not a whole Core execution or general SSA theorem,
and does not assert installed solver or enumerator parity.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Tests \
  +Silmaril.Cerberus.Bmc.CoreBoolSpine.Tests
```

## Generated static metadata

The optional `Effectful.CheckedMetadata` adapter replaces the leaf callback
and event-form metadata with checked rows from the source occurrences. It
assigns IDs `0` and `1` to the true and false arms respectively (a pure arm
emits no row), reuses the existing load/store/fence classifier, and checks
identity and polarity alignment before indexing the rows. Loads and stores
must have a literal C type and symbolic pointer. The script uses these event
forms in a single-ordinary-thread profile.

`generate_exact` relates every row positionally to its source occurrence,
including inactive arms. `vertex_exact` identifies the source occurrence,
classified row, generated action signature, and exact SMT event form at the
same Preexec vertex. Location and value facts and dependency candidates are
still supplied. This does not evaluate pointers, store values, or concrete
memory effects, and does not check C memory-order legality.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Tests
```

### First installed-checker gap

The local vertex theorem stops before the installed event map: it gives no
join from its source-occurrence paths to the installed `Event` constructors,
and it does not identify a caller's `sameLoc` cell with an installed
`same_loc` application. The next bounded target is **one read/write pair**:
validate both endpoints by occurrence provenance (not by numeric ID equality),
select their exact ordered installed equation, and prove that the local cell
computed from the joined address/index and span observations equals that
application in the same pre-block model. See the existing
[chain receipt](cerberus-bmc-chain-receipt.md) and
[`same_loc` equation checker](cerberus-bmc-same-location.md) for the separate
endpoint and equation checks on the pinned six-row profile. The pinned typed reader does **not** enter this adapter: its outermost
constructor is a strong sequence (`.sseq`), while `Effectful.view` accepts
only a Boolean `.let_` prefix or a terminal `.if_` at that point. The real
receipt regression checks that rejection and exercises the ordered cell on
the [shared chain receipt](cerberus-bmc-chain-receipt.md#one-ordered-installed-location-equation)
instead. A single joined cell does not
certify payload bindings, RF/coherence or CAT agreement, whole assertion
satisfaction, or blocking/enumeration completeness.

## One input selecting one read

[`Effectful.SelectedRead`](../../../Silmaril/Cerberus/Bmc/CoreBoolSpine/Effectful/SelectedRead/Thms.lean)
covers a direct `if input then load else pure` with no let prefix.
[`Source.expr`](../../../Silmaril/Cerberus/Bmc/CoreBoolSpine/Effectful/SelectedRead/Defs.lean)
retains the annotations, polarity, location, payload, literal C type, symbolic
pointer, memory order and pure alternative. `succeeds` proves that
`CheckedMetadata.generate [s.input] 0 s.expr deps` returns a result for
every instance. `partition` proves the corresponding partition check.

### Local realization from a model

For any successful Effectful lowering and satisfying tagged model,
[`Effectful.selected_guard_realizes`](../../../Silmaril/Cerberus/Bmc/CoreBoolSpine/Effectful/Thms.lean)
takes `v := Selected.decodeTags plan.keys.length ρ`. The same model satisfies
the fixed script at `v`. [`admit_realizes`](../../../Silmaril/Cerberus/Bmc/CoreBoolSpine/Thms.lean)
constructs one local environment binding every generated key to its own
decoded bit. For every program and all sufficient pure fuel, evaluating
the erased projection there returns `boolean (plan.guard v)`.

For this one-read shape, `SelectedRead.realizes` proves the tag must be
false and supplies that local binding and the empty trace at every positive
fuel. No caller environment is needed. Whether a program reaches the
constructed environment is a separate question.

### Agreement with an external input

For any program and positive pure fuel, `readout` assumes a Boolean binding
`env.lookup s.input = some (boolean b)` and a matching model cell
`ρ (Selected.tagName 0) = .bool b`. It proves that `Dynamics.evalUpdate`,
the compiled guard and the sole decoded coordinate agree. The existing
`InitializedGuardReadout.Trace` and the generated active IDs agree as follows.

| Input and tag | Unique lexical trace | Active IDs |
| --- | --- | --- |
| true | the original polarized load at path `[0]` in `env` | `[0]` |
| false | empty | `[]` |

The static carrier always contains that one row, with its source polarity
and order. The corresponding SMT event is an ordinary-thread-0 load and
its fixed witness activity equals `b`. This result requires no SAT premise.

`AtInput` conjoins satisfaction of the existing [selected script](cerberus-bmc-finite-valuations.md#model-selected-boolean-valuation)
with the Boolean cell equation above. Given the environment binding,
`holds_iff` characterizes this conjunction by sorted tags, the exact readout
and a passing RF/clock witness decoded from the same model. `sat_iff` removes
the model existential in favor of passing choices at the supplied bit.
The reverse direction uses `Selected.extend` on the encoded choices.

**The true input is unsatisfiable.** `no_writer` proves this for all supplied
location and value facts. The active read requires an active RF source of
write kind, and the only vertex is itself a load. The
[regressions](../../../Silmaril/Cerberus/Bmc/CoreBoolSpine/Effectful/SelectedRead/Tests.lean)
exhibit a satisfying false-tag model even when a separately supplied Core
environment takes the true arm. They also reject an integer tag that decodes
to the fallback value false.

A satisfiable active example needs a source-linked writer or initializer.
This slice leaves source typing and well-formedness, address evaluation,
payloads and concrete memory effects open. It supplies no race-freedom or
native solver claim. The existing report theorem `Selected.extract_of_holds`
can use `partition` on a satisfying model.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Tests \
  +Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Audits
```
