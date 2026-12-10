# Named TLA+ temporal denotations over mathematical data

Import `Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms`. Resolve the
parsed module registry with `Resolution.resolveWith .levelSyntax`, then
select a nullary source definition by its resolved `BindingId` with
`Temporal.lowerFormula registry externalLevels signature maxDepth id`.
`lowerState` and `lowerAction` select a state predicate or a two-endpoint
relation. Each entry checks levels on the supplied registry before lowering.
A constant or state predicate is also a formula. A raw action is rejected
in a formula position. `lowerStatement` selects an anonymous, proof-free
theorem expression at its resolved module-unit site, and
`lowerActionStatement` selects one of at most action level as a two-endpoint
relation, such as a projected proof step `Inv /\ [Next]_v => Inv'`. Each selector uses
the core data fragment by default and also accepts `.collections` with the
matching collection interpretation. `lowerState`, `lowerAction` and
`lowerFormula` also take `composition := true` to admit
[action composition](#action-composition). `lowerGuarantee` selects a
definition whose body is [`F -+-> G`](#guarantees).
[Entry points](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Defs.lean) ·
[Level checking](tla-expression-levels.md)

Supply an `Interpretation` with DataElab operations, Boolean policy and
admitted primitive interpretations. The pure-set and tagged adapters both
fit this interface. For example, use
`⟨policy.operations, policy.booleans, policy.external table⟩` with the tagged
numeric signature. Then use `checked.toFormula interpretation rigid` for a
standalone Simple TLA formula. The rigid valuation is fixed throughout
satisfaction. Each state is a total map from flexible declaration IDs to
values in the chosen carrier. A primed data operand uses the target map
and the same rigid valuation.
[Denotations](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Semantics.lean) ·
[DataElab adapters](tla-data-elab.md) · [Standalone semantics](tla.md#typed-simple-tla)

| Form | Lowering |
| --- | --- |
| State and step predicates | DataElab expressions in the selected fragment, with prime in step positions. Negation, the four binary Boolean operators, and junction lists compose predicates, including modal predicates, using the data Boolean policy. |
| Observations | A DataElab state expression or an inline flat tuple of such expressions. The evaluator compares their values position by position at the two endpoints. It rejects a retained prime even when a primitive level signature masks that operand's contribution. |
| `UNCHANGED e`, `[A]_e`, `<<A>>_e` | Observation equality, disjunction with equality, and conjunction with inequality, respectively. A square step can change coordinates outside its observation. |
| `ENABLED A` | Exists a successor flexible valuation satisfying the action at the current state. The witness ranges over the whole carrier at each coordinate. It is independent of any next state in a behavior. |
| `I!(ENABLED A)` (opt-in) | Under INSTANCE replay: exists a successor valuation of the home variables satisfying `A` from the host state with each home variable replaced. Primed home variables are bound, not substituted (book §17.8). [ENABLED under INSTANCE](#enabled-under-instance) |
| `A \cdot B` (opt-in) | Exists one intermediate flexible valuation that ends an `A` step from the source and starts a `B` step to the target. The witness ranges over the whole carrier at each coordinate, as for ENABLED. |
| Temporal Boolean composition | Negation, conjunction, disjunction, implication, equivalence and junction lists. State children contribute their truth at the current instant. |
| `[]F`, `<>F`, `F ~> G` | Standalone always, eventually and leads-to. The matching action forms are `[][A]_e` and `<><<A>>_e`. |
| `F -+-> G` (`lowerGuarantee` only) | The whole body of the selected definition. `guarantees` of the two lowered formulas: `F => G`, and for every `n`, including `0`, if some behavior of full valuations extends the first `n` states and satisfies `F`, then some such behavior extends the first `n + 1` states and satisfies `G`. |
| Rigid `\A` and `\E` | A temporal body may bind one or more ordinary names, with or without domains. Each witness ranges over the interpretation's value carrier and stays fixed throughout the body, including visits to later suffixes. |
| Flexible `\EE` and `\AA` | A comma-separated list of unbounded variable names. The body is a supported constant, state or temporal formula. Each existential takes a behavior with one additional state coordinate and hides that coordinate up to stuttering. The universal is the negated existential of the negated body. Under INSTANCE replay, `\AA` needs the `universalReplay` opt-in. [`\AA` under INSTANCE](#aa-under-instance) |
| `WF_e(A)` and `SF_e(A)` | Standalone weak and strong fairness of the changing steps of `A` under observation `e`. Fairness uses the same full successor space as ENABLED. |

Bounded temporal quantifiers check each domain as a core data expression at
state level or below, in the scope outside the entire binder list. They test
membership at the instant where the quantifier is evaluated. Universal bodies
are guarded by implication and existential bodies by conjunction. A domain
for a group of names supplies the same membership test for each name.
Resolved binder identities map to fresh witness slots. Nested data expansion
checks its scope against the active slots, and a primed operand reads the
same witnesses at the target endpoint. Level checking still enforces
operand rules and rechecks requirements after operator substitution.

## Flexible hiding

The resolver assigns each bound name its own lexical declaration ID. The
current state supplies an unprimed read, and the target state supplies a
primed read of the same coordinate. An observation can read any coordinate
in scope at its endpoint. ENABLED and fairness quantify over successors
in that same extended state space. A rigid variable in scope continues
to use one fixed value.

A flexible binder has temporal level. In its body each bound name has
state level. The level checker rejects a bare action operand, including
when a call supplies an action to a parameterized definition whose body
uses that parameter under a flexible binder. The parser accepts ordinary
unbounded identifiers. The resolver rejects duplicate binders, name
collisions in the active scope, and uses outside the binder body. A list
expands to nested single-name binders in source order. Flexible and rigid
binders may nest in either order wherever the body is admitted. The INSTANCE
selector admits flexible existential bodies with scalar
instance actuals, and universal ones with `universalReplay`
([`\AA` under INSTANCE](#aa-under-instance)). General modal arguments and
modal LET expansion remain outside the INSTANCE slice.
[Instance denotation](tla-instance-denotation.md#temporal-formulas)
[Specifying Systems §§8.8, 16.2.4 and 17.2](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=330) ·
[Pinned SANY binder syntax and scope](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/Generator.java#L3927)

Both source hiding and standalone General TLA use `hide`. Each witness
must satisfy the whole operand on its own extended behavior. Dropping the
bound coordinate leaves a behavior stutter-equivalent to the input suffix.
A hidden change can occur while the projection repeats a visible state.
The product-state binder inherits the checked reduction law.
[Lamport, *The Temporal Logic of Actions*, equations (48)–(49)](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf#page=33) ·
[Canonical reduction theorem](../../../Silmaril/Logic/Temporal/TLA/StutterReduction/Thms.lean) ·
[#3227](https://github.com/hiloopai/silmaril-lean/pull/3227)

The parsed `Delayed` example has a hidden Boolean that starts false.
A visible change is allowed only on a step where the hidden value moves
from true to false. Lean proves that an input with an immediate visible
change satisfies the hiding formula. Its witness first repeats the visible
state while setting the hidden value to true. Lean also rules out an
extension with exactly the input projection and rules out satisfaction on
a permanently unchanged visible behavior. Further parsed checks compare
a changing flexible witness to its rigid counterpart and exercise
universal, nested and mixed binders.
[Checked examples](../../../tests/semantics/tla-temporal-source/Flexible.lean)

The standalone semantics proves whole-state stutter invariance for every
lowered formula. Source raw actions remain relations on two endpoints. Data
predicates use the fixed interpretation's truth test and malformed-Boolean
policy. Once composition reaches temporal level, its Boolean connectives
combine propositions about behaviors.
[Action and stuttering laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean) ·
[Lamport, *Specifying Systems*, §16.2](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=330)

The temporal syntax expands nullary module operators at their original
resolved sites, including operators reached through EXTENDS. DataElab
leaves retain their ordinary first-order calls, LET expansion and data
binders. Lifting modal forms through parameterized calls, LET, value
constructors or IF is a further slice. Below temporal level, quantifiers
use the selected data fragment. Tuple patterns in temporal binders are outside
this source profile. Other boundaries include temporal primitives, action
composition outside nullary aliases, guarantees below the top of a
definition and checking source proofs.
This is a mathematical semantics with a source admission check.
There is no general source adequacy or finite model-checking claim.

Value-level tuple constructors require the collection fragment. The pinned
BoundedQueue fixture uses that fragment to check its source assumption,
specification and temporal safety statement.
[BoundedQueue source contract](tla-sequences.md#library-identity-and-source-check)

## Action composition

With `composition := true`, the resolved built-in `\cdot`, spelled in ASCII
or as `⋅`, lowers to `Predicate.compose`. Both operands are lowered as
actions, so constant, state and action operands are admitted.
Its denotation is the core `Action.compose`. A pair `(s, t)` satisfies
`A \cdot B` iff one intermediate state `m` satisfies `A(s, m)` and `B(m, t)`
(Specifying Systems §16.2.3). `Temporal.compose_iff` states this for a selected
definition. `actionIn_compose` states it for any selected state space
with a reader into flexible valuations. `Action.enabled_compose` unfolds
`ENABLED (A \cdot B)`.
[Core relation](../../../Silmaril/Logic/Temporal/TLA/Defs.lean) ·
[Denotation](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Semantics.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean) ·
[Specifying Systems §16.2.3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=330)

The premises of this slice are:

- **Full-state witness.** The intermediate state is a total valuation of
  every flexible declaration over the interpretation's carrier, like the
  ENABLED successor. Neither operand frames the coordinates it does not
  mention. Under a flexible binder, the witness ranges over the extended
  product space, not over the image of its projection.
- **Operand truth.** Each operand contributes through the interpretation's
  Boolean test, as for ENABLED.
- **INSTANCE replay.** Level replay of an instancee rejects `\cdot` with
  `instanceImplicitBinding`, as it rejects ENABLED. Lowering also refuses it
  on a replay path. The intermediate state is bound, so substitution does
  not distribute over `\cdot`. Pinned SANY accepts the replayed host, so this
  is a deliberate gap.
- **Substitution.** Operands reach nullary definitions at their home sites.
  A `\cdot` inside a parameterized operator body, a LET definition or an IF
  or CASE arm still reaches data lowering. That lowering rejects it as
  an unsupported built-in.
- **Opt-in.** Without the flag, the same definition fails with
  `unsupportedBuiltin` for `\cdot`. The default `.core` resolver profile
  rejects `\cdot` as `actionOrTemporal`.

The fixture parses `ActionComposition.tla`. `Chain == Set \cdot Copy` with
`Set == x' = TRUE` and `Copy == y' = x /\ x' = x` holds iff the target has
`x` and `y` both `TRUE`, from any source. `Copy` reads `x` at the intermediate
state, and a single `Copy` step from `x = FALSE` would leave `y = FALSE`.
`Mismatch == Left \cdot Right`, with `Left` setting `x' = TRUE` and `Right`
requiring `x = FALSE`, never holds. Separate witnesses for its two steps
exist whenever the target has `y = TRUE`. `Set \cdot (y' = y)` relates every
pair of states, and `TRUE \cdot TRUE` has action level and holds on every
pair. `ENABLED (Set \cdot Copy)` holds in every state, and the bracketed
`Spec` reduces to its initial and step conditions. The lowered terms are
`Predicate.compose` of each operand's own lowered body, and `⋅` lowers to
the same term as `\cdot`. Controls cover the missing opt-in, selection as a
state predicate or a bare formula, and constant operands. They also cover a
temporal operand, a primed composition, `UNCHANGED` and `[]` of a composition,
and INSTANCE replay. Every theorem passes a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/ActionComposition.lean) ·
[Sources and controls](../../../tests/semantics/tla-temporal-source/composition)

Pinned SANY gives `\cdot` level 2 with operand ceilings 2 and weights 0. It
matches all 11 fixture levels, including `CanChain` at 1 and `Spec` at 3.
SANY rejects the temporal-operand, primed and `UNCHANGED` controls because an
argument exceeds the operator's maximum level. It rejects `[]` of a
composition as an action not of form `[A]_v`. Pinned TLC stops on the
composed next-state relation with "The current version of TLC does not
support action composition". Its experimental `tlc2.tool.impl.Tool.cdot`
property is unused here. The TLC source marks it incomplete and notes that
substitution does not distribute over `\cdot`, so there is no TLC agreement
claim.
[SANY level table](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/BuiltInOperators.java#L111) ·
[TLC](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L1488-L1531)

```sh
python3 -I tests/semantics/tla-temporal-source/check.py --sany --tlc
```

## Guarantees

`lowerGuarantee` selects a nullary definition whose body is the resolved
built-in `-+->`, spelled in ASCII or as `⇸`. It lowers each operand as
`lowerFormula` would. `CheckedGuarantee.Sat` is the core `guarantees` of the
two formulas' satisfaction over behaviors of `State V`.
[Core definitions](../../../Silmaril/Logic/Temporal/TLA/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Thms.lean) ·
[Entry point](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Defs.lean)

| Reference | Definition |
| --- | --- |
| *Specifying Systems* §16.2.4, p. 316 | `σ ⊨ F -+-> G` is `(σ ⊨ F ⇒ G) ∧ ∀ n ∈ Nat : PrefixSat(n, F) ⇒ PrefixSat(n + 1, G)`, where `PrefixSat(n, H)` is `∃ behavior τ : (∀ i ∈ 0 .. (n - 1) : τ[i] = σ[i]) ∧ τ ⊨ H`. [p. 316](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=334) |
| §16.2.4, p. 315 | A formula is true of a finite prefix iff it is true of some infinite behavior extending that prefix. It is true of the empty prefix iff it is satisfiable. [p. 315](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=333) |
| §10.7, pp. 156–157 | `E -+-> M` means that `E` implies `M` and, for every `n`, if the safety property of `E` is not violated by the first `n` states, then the safety property of `M` is not violated by the first `n + 1` states. [p. 156](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=174) |

`Behavior.PrefixSat σ n H` is the book's `PrefixSat(n, H)`. A prefix length counts
states: length `n` fixes `σ 0, …, σ (n - 1)`, and length `0` fixes nothing. So
`prefixSat_zero` says that the empty prefix extends to `H` iff `H` is satisfiable,
and `prefixSat_one` reduces length one to the initial state.
`guarantees F G σ` quantifies `n` over every natural number, so the empty prefix
is included. `guarantees.iff` is the reference equation with the quantifiers
spelled out.

`Behavior.closure H` is the linear-time safety closure, which holds when every
finite prefix extends to `H`. Neither this library nor the pinned CSLib had one
to reuse. `prefixSat_closure` shows that a prefix extends to `closure H` iff it
extends to `H`. So `guarantees.iff_closure` gives the §10.7 reading, with the
safety properties of `F` and `G` in place of `F` and `G`. `guarantees.closure`
shows that a behavior that never violates the safety property of `F` never
violates that of `G`. `guarantees.initial` applies the empty prefix: when `F` is
satisfiable, the initial state extends to `G`. `guarantees.of_unsat` makes an
unsatisfiable assumption guarantee anything, and `guarantees.true_left_iff`
reduces `TRUE -+-> G` to `G`.

The premises of this slice are:

- **Universe of behaviors.** The extending behaviors range over every
  `Nat → State V`: total valuations of every flexible declaration over the
  interpretation's carrier. This is the same full-state space as the ENABLED
  successor. The operands read only their own coordinates.
- **Top-level only.** The guarantee must be the body of the selected
  definition. `lowerFormula` still rejects `-+->` as `unsupportedFormula`,
  both at the top and inside a formula such as `[]P /\ (F -+-> G)`. Lifting it
  into `Formula` would need its meaning at later instants and its stuttering
  behavior. Neither is proved here, so the core `Formula` keeps its
  constructors. `CheckedFormula.sat_stutterInvariant` covers each operand,
  not the guarantee.
- **INSTANCE replay.** The prefix extensions quantify over whole behaviors of
  the target space, so level replay of an instancee rejects `-+->` with
  `instanceImplicitBinding`, as it rejects ENABLED and `\cdot`. Pinned SANY
  accepts the replayed host, so this is a deliberate gap.
- **Levels.** `-+->` has the `~>` signature. Its result is temporal for any
  operands, and an action-level operand fails a `nonAction` requirement. The
  default `.core` resolver profile still rejects it as `actionOrTemporal`.

The fixture parses `Guarantees.tla` with `VARIABLES x, y`, `Env == [](y = TRUE)`
and `Sys == [](x = TRUE)`. `Contract == Env -+-> Sys` lowers to the lowered
bodies of `Env` and `Sys`, and `⇸` lowers to the same pair. `contract_iff`
proves that `Contract` holds iff, for every `n`, `y` holding at states
`0 .. n - 1` makes `x` hold at state `n`.

| Behavior (states as `(x, y)`) | Checked |
| --- | --- |
| `(T,T)`, `(T,F)`, then `(F,F)` | `late_contract`: `Contract` holds while `Env` and `Sys` both fail. `-+->` does not require `G` to hold. |
| `(T,T)`, then `(F,F)` | `same_implication_not_contract`: `Env => Sys` holds, but `Contract` fails because both fail at state 1. `every_extension_differs`: under a reading in which every extension of a prefix must satisfy the property, no prefix satisfies `Env`, so `Contract` would hold. |
| `(T,T)`, then `(F,T)` | `initial_not_leadsTo`: `Initial == (y = TRUE) -+-> (x = TRUE)` holds, but `(y = TRUE) ~> (x = TRUE)` fails. |
| `(F,F)`, then `(T,F)` | `empty_prefix`: `Initial` fails only through the empty prefix. No prefix of one or more states extends to `y = TRUE`. Leads-to and the implication at state 0 both hold. |
| Any | `vacuous_all`: `FALSE -+-> Sys` holds. `valid_iff`: `TRUE -+-> Sys` holds iff `Sys` does. |

Controls cover `lowerFormula` on `Contract` and on the nested form, and
`lowerGuarantee` on leads-to, implication, a conjunction and a plain formula.
They also cover an action-level operand on either side and INSTANCE replay
through both entry points. All 36 core, entry-point and fixture declarations
pass a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/Guarantees.lean) ·
[Sources and controls](../../../tests/semantics/tla-temporal-source/guarantees)

Pinned SANY gives `-+->` level 3, with operand ceilings 3 and weights 0, the
same signature as `~>`. It matches all 10 fixture levels. For an
action-level operand on either side it reports "Action used where only
temporal formula or state predicate allowed". It accepts the replayed host.
Pinned TLC has no `-+->` evaluator: its predicate and ENABLED evaluators stop
on it, and its liveness translation has no case for it. With
`PROPERTY [](y = TRUE) -+-> [](x = TRUE)`, TLC stops with "TLC cannot handle
the temporal formula" at the span of the guarantee. So there is no TLC
agreement claim.
[SANY level table](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/BuiltInOperators.java#L112) ·
[SANY operand check](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/semantic/OpApplNode.java#L1074-L1087) ·
[TLC evaluator](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L2835-L2839) ·
[TLC liveness](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tlc2/tool/liveness/Liveness.java#L548-L567)

The same `check.py --sany --tlc` command runs these oracles.

## ENABLED under INSTANCE

With `enabledReplay := true`, `lowerAction` and `lowerFormula` admit a direct
`ENABLED A` in a body replayed through a module-level INSTANCE. It lowers to
`Predicate.enabledFrom binds p`. Without the flag, level replay still rejects
ENABLED with `instanceImplicitBinding`, as before. The flag does not admit
`\cdot`, `-+->`, `WF`/`SF`, `\AA` or ENABLED as an operator argument.
[Denotation](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Semantics.lean) ·
[Lowering](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Defs.lean) ·
[Level opt-in](../../../Silmaril/Logic/Temporal/TLA/Resolution/Levels/Defs.lean)

| Reference | Rule |
| --- | --- |
| *Specifying Systems* §17.8, [pp. 335–337](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=353) | Primed variables in `ENABLED A` are bound. Before substituting, every primed occurrence of a declared variable `q` of the instancee inside `ENABLED A` becomes a new symbol `$q` bound by ENABLED. Then the replacements are substituted for the remaining occurrences. With `x <- z, y <- z`, `I!(ENABLED (x' = 0 /\ y' = 1))` is `ENABLED ($x' = 0 /\ $y' = 1)`, which is `TRUE`. Naive substitution gives `ENABLED (z' = 0 /\ z' = 1)`, which is `FALSE`. `I!C` and `I!B(I!A)` differ for `B(d) == ENABLED d`, so instantiation does not distribute over ENABLED, WF or SF. |
| §17.5.5, [p. 330](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=348) | A variable of a nonconstant instancee is replaced by an expression of level 0 or 1. Instance parameters `p` of `I(p) == INSTANCE …` are constant-level declarations, and `I!Op` is a λ expression over them. |
| *TLA+ Version 2*, §5.2, [pp. 7–8](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=10) and §4.2, [pp. 5–6](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=8) | Action and temporal operators are not Leibniz (substitutive). `ASSUME VARIABLE x, VARIABLE y PROVE ENABLED x' # y'` is valid only because `x` and `y` are declared as variables, and substituting `z` for both makes it false. |

The two state spaces are the host's and the instancee's (home). Let `f` map a
host state `s` to the home state in which each home variable `q` has the value
of its replacement at `s`. Then

- the reference reading is `I!(ENABLED A)(s) = ∃ u ∈ home states : A(f s, u)`;
- the tempting reading, `ENABLED (I!A)(s)`, is the pullback
  `∃ t ∈ host states : A(f s, f t)`. This is `(Action.comap f A).enabled s`.

`Action.enabled_comap_iff` states exactly how they relate: the pullback is the
reference reading with the successor restricted to the range of `f`.
`Action.enabled_of_enabled_comap` gives the implication from the pullback to the
reference reading. `Action.enabled_comap_iff_of_range` gives equality when every
home successor at `f s` is an image of `f`, and
`Action.enabled_comap_iff_of_surjective` gives it for a surjective `f`.
`Action.enabled_comap_diagonal` shows that the hypothesis cannot be dropped,
using the diagonal `b ↦ (b, b)`.
[Core definitions](../../../Silmaril/Logic/Temporal/TLA/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Thms.lean)

The lowering follows the book's renaming. Inside the operand, each home
variable of the current replay frame reads its own coordinate, so `p` is the
home definition over home coordinates. `binds` keeps each variable's replacement.
`substituteState binds` overrides those coordinates of the host state with the
replacements at the source. The successor is a full valuation, covering the
renamed `$q` and every host coordinate. `enabledFrom_iff` and
`actionIn_enabledFrom` state the equation. The fixture exercises nullary home
definitions only. Home operator parameters with primed actuals are not tested.
[Laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean)

The premises of this slice are:

- **State-level replacements.** Each variable replacement must lower to a term
  with no prime, in the enclosing witness slots. Otherwise the lowering fails
  (`primeInState` or `invalidExpansion`). Pinned SANY rejects a primed actual
  for a variable replacement, and the level checker does too.
- **Distinct coordinates.** Home variables are declared in the instancee, so
  their identities never coincide with host coordinates or binders.
- **One level.** A replayed ENABLED inside the operand of another replayed
  ENABLED fails with `unsupportedFormula`. Pinned TLC evaluates the nested
  probe below to the reference value, but this slice does not claim it.
- **Full-state witness and operand truth** are as for ENABLED outside replay.

The fixture parses `EnabledHost.tla`, which instantiates `EnabledHome.tla` as
`I(a) == INSTANCE EnabledHome WITH x <- a, y <- a` and
`J == INSTANCE EnabledHome WITH x <- z, y <- w`. `I(z)` maps every host state
onto the diagonal `x = y`, so it is not surjective. The home module defines
`Split == x' = TRUE /\ y' = FALSE`, `Swap == x' = y /\ y' = ~x` and their
ENABLED forms. Over the Boolean carrier:

| Host definition | Lowered | Kernel-checked value |
| --- | --- | --- |
| `Bound == I(z)!CanSplit` | `enabledFrom [(x, z), (y, z)] Split`, by `rfl` | `TRUE` in every state (`bound_iff`, `bound_all`) |
| `Pulled == ENABLED I(z)!Split` | the pullback of `Split` along the diagonal map (`pulled_iff`) | `FALSE` in every state (`pulled_never`) |
| `Swapped == I(z)!CanSwap` | `enabledFrom [(x, z), (y, z)] Swap`, by `rfl` | `TRUE`: the unprimed `y` and `x` read `z` at the source (`swapped_all`) |
| `SwapPulled == ENABLED I(z)!Swap` | ENABLED of `z' = z /\ z' = ~z` | `FALSE` (`swapPulled_never`) |
| `Guarded == I(z)!Guard`, `Guard == ENABLED (x /= y /\ x' = x)` | `enabledFrom` with an unprimed guard | `FALSE`: the source is substituted, not free (`guarded_never`) |
| `Onto == J!CanSplit`, `OntoPulled == ENABLED J!Split` | `enabledFrom [(x, z), (y, w)] Split` and its pullback | both `TRUE` (`onto_all`) |

So the tempting equation `I!(ENABLED A) = ENABLED (I!A)` fails in every state
(`bound_ne_pulled`), and `pulled_imp_bound` is the general implication at this
instance. Controls cover each opt-in: without `enabledReplay`, `Bound`,
`Pulled` and `Onto` are rejected at the home ENABLED. `NestedBound` is rejected
at the inner ENABLED, and `I(z')!Peek` fails a level requirement. With the flag
still set, replay of `\cdot`, `-+->`, `WF_x` and `\AA` is still rejected with
`instanceImplicitBinding`. All 20 core, entry-point and fixture declarations
pass a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/EnabledReplay.lean) ·
[Sources and controls](../../../tests/semantics/tla-temporal-source/enabled)

Pinned SANY accepts the host and home modules, with levels 2 for `Split` and
`Swap` and 1 for every ENABLED definition, replayed or not. It rejects
`I(z')!Peek` because "The level of argument 1 exceeds the maximum level allowed
by the operator". Pinned TLC checks the invariant `Reference`, the conjunction
of the eight reference values including `I(z)!Nested`, on all four initial
states of `TlcEnabled.tla`. It reports a violation of `Pulled` in the initial
state. So pinned TLC binds the primed home variables as the book requires.
Pinned TLAPS `1.6.0-pre` proves `Bound`, `NotPulled`, `Swapped`,
`NotSwapPulled` and `NotGuarded` with `ExpandENABLED`. It does not prove the
opposite values `WrongBound` and `WrongPulled`.
[TLC probe](../../../tests/semantics/tla-temporal-source/enabled/tlc) ·
[TLAPS probe](../../../tests/semantics/tla-temporal-source/enabled/tlaps)

```sh
python3 -I tests/semantics/tla-temporal-source/check.py --sany --tlc --tlapm
```

## WF under INSTANCE

With `weakFairReplay := true`, `lowerFormula` admits `WF_e(A)` in a body replayed
through a module-level INSTANCE. It lowers to `Form.fairnessFrom .weak p obs binds q homeObs`.
Without the flag, level replay still rejects WF with `instanceImplicitBinding`, as
before, whether or not `enabledReplay` is set. The flag does not admit `SF`, which has
its own opt-in ([SF under INSTANCE](#sf-under-instance)),
`\cdot`, `-+->`, `\AA` or a direct ENABLED, and other selectors do not take it.
[Denotation](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Semantics.lean) ·
[Lowering](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Defs.lean) ·
[Level opt-in](../../../Silmaril/Logic/Temporal/TLA/Resolution/Levels/Defs.lean)

| Reference | Rule |
| --- | --- |
| *Specifying Systems* §16.2.4, [p. 314](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=332) | `WF_e(A) ≜ □◇¬(ENABLED ⟨A⟩_e) ∨ □◇⟨A⟩_e`, with `⟨A⟩_e ≜ A ∧ (e' ≠ e)`. Chapter 8, [p. 97](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=115), shows the equivalent forms (8.7)–(8.9). |
| §17.8, [pp. 335–337](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=353) | Instantiation distributes over priming, `□` and the Boolean operators, but not over ENABLED. Therefore it does not distribute over WF or SF, which are defined from ENABLED. The primed home variables in `ENABLED ⟨A⟩_e`, including those in `e'`, become bound symbols `$q` before substitution. |

So `I!WF_e(A)` is `□◇¬I!(ENABLED ⟨A⟩_e) ∨ □◇⟨Ā⟩_ē`, where `Ā` and `ē` are `A`
and `e` with every home variable substituted. With `f` the host-to-home state map
of the [ENABLED section](#enabled-under-instance):

- an actual step is a host step `s → t` with `A(f s, f t)` and `e(f t) ≠ e(f s)`;
- the enabledness test is `∃ u ∈ home states : A(f s, u) ∧ e(u) ≠ e(f s)`.

The tempting reading `WF_ē(Ā)` takes the same steps but tests
`∃ t ∈ host states : A(f s, f t) ∧ e(f t) ≠ e(f s)`.

The core definitions reuse the original fairness semantics. `Formula.weakFairWhen A f
enabled` is `WF_f(A)` with its enabledness test supplied, and `weakFair A f` is
`weakFairWhen A f (A.angle f).enabled` by `rfl` (`weakFair_eq_weakFairWhen`).
`Formula.weakFairFrom g A f` is `weakFairWhen (A.comap g) (f ∘ g)` with the test
`(A.angle f).enabled (g s)`. Through the identity map it is `weakFair A f`
(`weakFairFrom_id`). WF of the pullback is `weakFairWhen` with the test
`((A.angle f).comap g).enabled` (`weakFair_comap`, by `rfl`). The laws are:

- `holds_weakFairWhen` and `holds_weakFairFrom` restate (8.9).
- `weakFair_comap_of_weakFairFrom` is the general implication from the reference
  reading to the pullback.
- `weakFairFrom_eq_of_range` gives equality, as formulas, when every image with an
  `⟨A⟩_f` successor also has an image successor: the two tests then agree pointwise.
  `weakFairFrom_iff_of_range` restates it per behavior, and `weakFairFrom_iff_of_surjective`
  covers a surjective `g`.
- `weakFairFrom_diagonal` shows that the hypothesis cannot be dropped. Along
  `c ↦ (c, c)` and `⟨u' = (TRUE, FALSE)⟩_id`, the reference reading fails on every
  Boolean behavior and the pullback holds on every one.

[Core definitions](../../../Silmaril/Logic/Temporal/TLA/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Thms.lean) ·
[Proofs](../../../Silmaril/Proofs/Logic/Temporal/TLA/Temporal.lean)

The lowering lowers the action and subscript twice:

- `p` and `obs` use the ordinary substituting replay, so they read actual host steps;
- `q` and `homeObs` use the bound frame of a replayed ENABLED, in which each home
  variable reads its own coordinate.

`binds` keeps the replacements. Its test is the replayed ENABLED of `⟨q⟩_homeObs`
(`toFormulaIn_weakFairFrom`). This keeps the subscript exact: `e'` is read at the
bound successor in the test, and at the host successor in the steps. The lowering
does not assume that `p` is `q` read through `substituteState binds`.
`toFormulaIn_weakFairFrom_of_agree` turns that agreement into
`Formula.weakFairFrom`, but only as a hypothesis, which the fixture proves for
each parsed definition. The ENABLED section's premises apply to the test:
state-level replacements, distinct coordinates and one level. A replayed WF
whose operand contains ENABLED is refused: without `enabledReplay` at the level
check, and with it by the lowering, since the bound copy `q` would nest a
replayed ENABLED.
[Laws](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean)

The fixture parses `FairHost.tla`, which instantiates `FairHome.tla` with the
diagonal `I(a)` and the onto `J` of the ENABLED fixture. The home module defines
`Split == x' = TRUE /\ y' = FALSE`, `Fair == WF_<<x, y>>(Split)` and
`FairX == WF_x(Split)`. Over the Boolean carrier, for every behavior:

| Host definition | Lowered, by `rfl` | Kernel-checked value |
| --- | --- | --- |
| `Bound == I(z)!Fair` | `fairnessFrom .weak` with steps `⟨z' = TRUE /\ z' = FALSE⟩_<<z, z>>`, binds `[(x, z), (y, z)]` and home `⟨Split⟩_<<x, y>>` | `FALSE` (`bound_never`). The home test is TRUE at every image and no host step takes it. |
| `Pulled == WF_<<z, z>>(I(z)!Split)` | `fairness .weak` with the same steps and subscript | `TRUE` (`pulled_all`). It is never enabled. |
| `BoundX == I(z)!FairX` | the same, with subscripts `<<z>>` and `<<x>>` | `TRUE` iff `z` is infinitely often `TRUE` (`boundX_iff`). The test needs `TRUE # z`. |
| `Onto == J!Fair`, `OntoPulled == WF_<<z, w>>(J!Split)` | binds `[(x, z), (y, w)]` | equal (`onto_iff`, by `weakFairFrom_iff_of_range`) |

`bound_formula` and `pulled_formula` identify the lowered formulas with
`Formula.weakFairFrom` and with WF of the pullback along the diagonal.
`bound_imp_pulled` instantiates the general implication, and
`pulled_and_not_bound` refutes `I!WF_e(A) = WF_ē(Ā)` on every behavior.

The controls cover each opt-in:

- Without `weakFairReplay`, `Bound`, `Pulled` and `Onto` are rejected at the home WF,
  with or without `enabledReplay`.
- `SF` (`FairStrongHost.tla`) is rejected with both flags set; it needs `strongFairReplay`.
- With the flag set, replay of `\cdot`, `-+->`, `\AA` and a direct ENABLED is still
  rejected, and so is ENABLED inside a replayed WF operand, with or without
  `enabledReplay`.

All 24 core, entry-point and fixture declarations pass a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/FairnessReplay.lean) ·
[Sources and controls](../../../tests/semantics/tla-temporal-source/fairness)

Pinned SANY accepts both hosts, with level 2 for `Split` and level 3 for every WF,
replayed or not.

Pinned TLC checks `TlcFair.tla` against a spec that allows every step. These hold:

- `~I(z)!Fair` and `WF_<<z, z>>(I(z)!Split)`;
- both implications between `I(z)!FairX` and `[]<>(z = TRUE)`;
- both implications between `J!Fair` and `WF_<<z, w>>(J!Split)`.

It reports a violation of the property `I(z)!Fair`. The pinned TLC cannot check
a temporal `<=>`, so each equivalence is checked as two implications.

Pinned TLAPS `1.6.0-pre` proves the replayed test `I(z)!CanSplit`, `~ENABLED
<<I(z)!Split>>_<<z, z>>`, `~I(z)!Fair` and `WF_<<z, z>>(I(z)!Split)` with
`ExpandENABLED` and `PTL`. It leaves the opposite values unproved. Its obligations
show the §17.8 expansion of `I!Fair(a)`:
`<>[]ENABLED(LAMBDA y_1, x_1 : x_1 = TRUE /\ y_1 = FALSE /\ ~(x_1 = a /\ y_1 = a))
=> []<><<I!Split(a)>>_<<a, a>>`. Each primed home variable gets its own bound
successor, including inside the subscript, while the step disjunct is substituted.
[TLC probe](../../../tests/semantics/tla-temporal-source/fairness/tlc) ·
[TLAPS probe](../../../tests/semantics/tla-temporal-source/fairness/tlaps)

Not claimed:

- SF under this flag. It has its own, in [SF under INSTANCE](#sf-under-instance).
- WF as an operator argument, or inside nested instances beyond the tested frames.
- Home operator parameters with primed actuals.
- Refinement across WF.

## SF under INSTANCE

With `strongFairReplay := true`, `lowerFormula` admits `SF_e(A)` in a replayed body.
It lowers to `Form.fairnessFrom .strong p obs binds q homeObs`, the same constructor,
operands and bound-successor test as [WF under INSTANCE](#wf-under-instance). Only
the fairness kind differs. `Levels.check … (replayStrongFair := true)` admits SF at
the level check. The flags are independent: WF and SF in a replayed body each need
their own. The defaults, the other selectors and the ENABLED, `\cdot`, `-+->` and `\AA`
guards are unchanged. Level replay checks a whole instancee and every unit of the
registry, so one home SF makes every replay of that module need `strongFairReplay`.

| Reference | Rule |
| --- | --- |
| *Specifying Systems* §16.2.4, [p. 314](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=332) | `SF_e(A) ≜ ◇□¬(ENABLED ⟨A⟩_e) ∨ □◇⟨A⟩_e`. It has the same operands as WF and differs only in the cadence of the failed test: eventually always, not infinitely often. |
| §17.8, [pp. 335–337](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=353) | As for WF: instantiation does not distribute over ENABLED, so the primed home variables of `ENABLED ⟨A⟩_e`, including the subscript's `e'`, are bound before substitution. |

So `I!SF_e(A)` is `◇□¬I!(ENABLED ⟨A⟩_e) ∨ □◇⟨Ā⟩_ē`:

- its actual steps are host steps `s → t` with `A(f s, f t)` and `e(f t) ≠ e(f s)`, as for WF;
- its test is `∃ u ∈ home states : A(f s, u) ∧ e(u) ≠ e(f s)`, also as for WF;
- the formula holds when the test eventually fails forever, or when actual steps recur.

The semantics share one constructor. `Form.toFormulaIn` interprets
`fairnessFrom kind` as `Form.fairWhen kind` over the same steps and test.
`fairWhen .weak` is `Formula.weakFairWhen` and `fairWhen .strong` is the new
`Formula.strongFairWhen`. `strongFair A f` is `strongFairWhen A f (A.angle f).enabled` by
`rfl` (`strongFair_eq_strongFairWhen`), so the default SF definition is unchanged.
`Formula.strongFairFrom g A f` is `strongFairWhen (A.comap g) (f ∘ g)` with the test
`(A.angle f).enabled (g s)`. It is `strongFair A f` through `id` (`strongFairFrom_id`),
and SF of the pullback differs only in the test (`strongFair_comap`, by `rfl`). The laws are:

- `holds_strongFairWhen` and `holds_strongFairFrom` give the recurrent-enabledness reading.
- `strongFairWhen_implies_weakFairWhen` and `strongFairFrom_implies_weakFairFrom` hold for the same steps and test.
- `strongFair_comap_of_strongFairFrom` is the general implication to the pullback.
- `strongFairFrom_eq_of_range` gives equality, as formulas, under the range hypothesis of
  `weakFairFrom_eq_of_range`. Both rewrite the test with the same pointwise law
  (`Proofs.…enabled_iff_of_range`), so the onto agreement is shared rather than re-proved.
  `strongFairFrom_iff_of_range` and `strongFairFrom_iff_of_surjective` restate it per behavior.

`toFormulaIn_fairnessFrom` identifies the test with the replayed ENABLED for either
kind. `toFormulaIn_fairnessFrom_of_agree` is the bridge under the explicit agreement
hypothesis, with `toFormulaIn_weakFairFrom_of_agree` and
`toFormulaIn_strongFairFrom_of_agree` as its two cases.
[Core definitions](../../../Silmaril/Logic/Temporal/TLA/Defs.lean) ·
[Laws](../../../Silmaril/Logic/Temporal/TLA/Thms.lean) ·
[Bridge](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean)

The fixture parses `StrongHost.tla`, which instantiates `StrongHome.tla` with the
diagonal `I(a)` and the onto `J`. The home module defines `Split == x' = TRUE /\ y' = FALSE`,
`Guarded == x = TRUE /\ Split`, `Strong == SF_<<x, y>>(Split)`,
`StrongGuarded == SF_<<x, y>>(Guarded)` and `WeakGuarded == WF_<<x, y>>(Guarded)`. Over
the Boolean carrier:

| Host definition | Lowered, by `rfl` | Kernel-checked value |
| --- | --- | --- |
| `Bound == I(z)!Strong` | `fairnessFrom .strong` with steps `⟨z' = TRUE /\ z' = FALSE⟩_<<z, z>>`, binds `[(x, z), (y, z)]` and home `⟨Split⟩_<<x, y>>` | `FALSE` on every behavior (`bound_never`) |
| `Pulled == SF_<<z, z>>(I(z)!Split)` | `fairness .strong` with the same steps | `TRUE` on every behavior (`pulled_all`) |
| `StrongGuarded == I(z)!StrongGuarded` | `fairnessFrom .strong` with home `⟨Guarded⟩_<<x, y>>` | `TRUE` iff `<>[](z = FALSE)` (`strongGuarded_iff`) |
| `WeakGuarded == I(z)!WeakGuarded` | `fairnessFrom .weak` with the same operands | `TRUE` iff `[]<>(z = FALSE)` (`weakGuarded_iff`) |
| `GuardedPulled == SF_<<z, z>>(I(z)!Guarded)` | `fairness .strong` | `TRUE` on every behavior (`guardedPulled_all`) |
| `Onto == J!Strong`, `OntoPulled == SF_<<z, w>>(J!Split)` | binds `[(x, z), (y, w)]` | equal (`onto_iff`, by `strongFairFrom_iff_of_range`) |

The replayed test of `Guarded` is `z = TRUE` (`guarded_enabled_iff`), and no host step
takes `I(z)!Guarded`. On `alternating`, where `z` alternates, the test succeeds and fails
infinitely often and no counted step occurs (`alternating_intermittent`). There the
replayed WF holds and the replayed SF fails (`weak_and_not_strong`).
`strongGuarded_imp_weakGuarded` is the general direction. `pulled_and_not_bound`
refutes `I!SF_e(A) = SF_ē(Ā)` on every behavior.

The controls:

- Without `strongFairReplay`, every host definition is rejected at the home `Strong`
  (unit 3), whatever the other flags. Without `weakFairReplay`, it is rejected at the
  home `WeakGuarded` (unit 5).
- The SF flag alone lowers the SF-only `FairStrongHost.tla` to `fairnessFrom .strong`.
- With the flag set, `\cdot`, `-+->`, `\AA`, a direct ENABLED and ENABLED inside a
  replayed SF operand stay rejected.

All 39 core, entry-point and fixture declarations pass a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/StrongFairnessReplay.lean) ·
[Sources](../../../tests/semantics/tla-temporal-source/fairness)

Pinned SANY accepts `StrongHost.tla`. `Split` and `Guarded` have level 2, and every SF
and WF, replayed or not, has level 3.

Pinned TLC checks `TlcStrong.tla` against a spec that allows every step. These hold:

- `~I(z)!Strong`, `SF_<<z, z>>(I(z)!Split)` and `SF_<<z, z>>(I(z)!Guarded)`;
- both implications between `I(z)!StrongGuarded` and `<>[](z = FALSE)`;
- both implications between `I(z)!WeakGuarded` and `[]<>(z = FALSE)`;
- `I(z)!StrongGuarded => I(z)!WeakGuarded`;
- both implications between `J!Strong` and `SF_<<z, w>>(J!Split)`.

It reports violations of `I(z)!Strong` and of `I(z)!WeakGuarded => I(z)!StrongGuarded`.

Pinned TLAPS `1.6.0-pre` proves the following with `ExpandENABLED` and `PTL`:

- `~I(z)!Strong` and `SF_<<z, z>>(I(z)!Split)`;
- the replayed test `I(z)!CanGuarded <=> z = TRUE`;
- `I(z)!StrongGuarded <=> <>[]~(z = TRUE)` and `I(z)!WeakGuarded <=> []<>~(z = TRUE)`;
- `[]<>(z = TRUE) /\ []<>~(z = TRUE) => I(z)!WeakGuarded /\ ~I(z)!StrongGuarded`.

It leaves the opposite values unproved, including `I(z)!WeakGuarded => I(z)!StrongGuarded`.
TLAPS does not type `z`, so these statements use `~(z = TRUE)`, not `z = FALSE`.
[TLC probe](../../../tests/semantics/tla-temporal-source/fairness/tlc) ·
[TLAPS probe](../../../tests/semantics/tla-temporal-source/fairness/tlaps)

Not claimed:

- SF as an operator argument, or inside nested instances beyond the tested frames.
- Nested replayed ENABLED inside an SF operand.
- Home operator parameters with primed actuals.
- Refinement across SF.

## `\AA` under INSTANCE

With `universalReplay := true`, `lowerFormula` admits `\AA` in a replayed body.
`Levels.check … (replayUniversal := true)` admits it at the level check. It lowers
to `Form.flexQuant .forall`, the constructor of standalone `\AA`. Its binder gets a
coordinate of its own, chosen as replayed `\EE` chooses one by default. The defaults,
the other selectors and the ENABLED, WF, SF, `\cdot` and `-+->` guards are unchanged.
Level replay checks a whole instancee, so one home `\AA` makes every replay of that
module need the flag.

| Reference | Rule |
| --- | --- |
| *Specifying Systems* §16.2.4, [pp. 314–316](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=332) | `σ ⊨ \EE x : F` iff `τ ⊨ F` for some `τ` with `σ ∼ₓ τ`: `♮σ` and `♮τ`, with stuttering removed, agree except at `x`. `\AA x : F ≜ ¬(\EE x : ¬F)`. |
| §17.8, [pp. 335–338](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=353) | Instantiation distributes over every operator except those that bind identifiers implicitly: ENABLED, `\cdot` and the operators defined from them, and `-+->`. A capturing substitution is ruled out by α conversion, as for `∃` (p. 337, note 9). |

So `I!(\AA h : F)` is `\AA h : I!F` with `h` renamed apart from the substituted
expressions. It quantifies over extensions of the host behavior up to stuttering,
not over a value at each instant or over extensions with exactly the visible
projection. `sat_flexQuant_forall` is that replay equation for the lowered form. The
binder is read through `extendState`, and every home variable through its
substituted host expression.

Core laws:

- `forall_hide_map_iff` is the universal dual of `hide_map_iff`.
- `Formula.sat_existsFlex_map_iff` and `Formula.sat_forallFlex_map_iff` state that `\EE`
  and `\AA` of a formula read through a visible-state map `f` are the quantifiers at
  the image `σ.map f`. Unlike ENABLED, WF and SF, the explicit binders commute with the map.
- `Formula.forallFlex_exact` specializes `\AA` to extensions with exactly the visible projection.
  The converse fails, as the fixture shows.

[Laws](../../../Silmaril/Logic/Temporal/TLA/Thms.lean) ·
[Bridge](../../../Silmaril/Logic/Temporal/TLA/DataElab/Temporal/Thms.lean)

The fixture parses `HidingHost.tla`, which instantiates `HidingHome.tla`. The home module defines
`NoDelay == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_x) => [](x = TRUE)`, together with
`Body`, the same formula with the hidden variable declared as `b`. The host declares its own `h`,
spelled like the home binder, and defines `I == INSTANCE HidingHome WITH x <- h, b <- z`,
`K(k) == INSTANCE HidingHome WITH x <- h, b <- k`, `Bound == I!NoDelay` and
`Distributed == \AA k : K(k)!Body`. Over the Boolean carrier:

| Check | Kernel-checked or lowered value |
| --- | --- |
| Binding | `Bound` lowers to `flexQuant .forall` at the home binder's coordinate, whose conclusion reads the host `h`. The captured text `HidingCaptured.tla` binds the host's `h`, and the resolver rejects it. |
| Reference value | `Bound` holds iff `[](h = TRUE)` (`bound_iff_always`). The quantifier ranges over every extension up to stuttering (`bound_iff`). Inserting a stutter step before each visible change lets a hidden `h` meet the hypothesis (`body_all_iff`). |
| Distribution | `Bound ⇔ Distributed` on every behavior (`bound_iff_distributed`). |
| Captured reading | `CapturedReading.tla` reads the captured text without a host `h`, and it fails on every behavior (`captured_never`). On `top`, `Bound` holds and the captured reading fails (`bound_and_not_captured`). |
| Exact projection | On `drop`, where `h` falls at the first step, every extension with exactly the visible projection satisfies the body vacuously (`drop_exact`), and `Bound` fails (`exact_and_not_bound`). |
| Pullback | `Bound` agrees with the home `NoDelay` at the image of `homeOf` (`bound_iff_pulled`, by `Formula.sat_forallFlex_map_iff`). |

The controls:

- Without `universalReplay`, `Bound` and `Distributed` are rejected at the home
  `NoDelay` (unit 1), under every combination of the other flags.
- With the flag set, `\cdot`, `-+->` and a direct ENABLED stay rejected. ENABLED, WF and SF
  inside a replayed `\AA` body keep their own opt-ins.
- A bare action body, `\AA h : h' = x`, fails the §17.2 non-action requirement.

All 16 core, bridge and fixture declarations pass a transitive axiom audit.
[Lean fixture](../../../tests/semantics/tla-temporal-source/UniversalReplay.lean) ·
[Sources](../../../tests/semantics/tla-temporal-source/hiding)

Pinned SANY accepts `HidingHost.tla` and `CapturedReading.tla`. `Bound`,
`Distributed`, `NoDelay`, `Body` and `Captured` have level 3. It rejects
`HidingCaptured.tla` with "Multiply-defined symbol 'h'". It also gives
`\AA h : h' = x` level 3 instead of rejecting it, the known difference recorded in
[Expression levels](tla-expression-levels.md). Pinned TLC rejects the replayed `\AA`
in `TlcHiding.tla` as a temporal formula it cannot handle, and the reported span is the home
`\AA`. It does the same for a replayed `\EE`.
[TLC probe](../../../tests/semantics/tla-temporal-source/hiding/tlc)

```sh
python3 -I tests/semantics/tla-temporal-source/check.py --sany --tlc
```

There is no TLAPS gate for `\AA`. An informational run of the `290e5f0` build
([accepted archives](tla-instance-theorems.md#pinned-tools)) expands `I!NoDelay`
with the renamed binder:
`\AA h_1 : h_1 = FALSE /\ [][h_1 = TRUE /\ h_1' = FALSE]_(h) => [](h = TRUE)`.
It proves none of `Bound ⇔ Distributed`, either implication between `Bound` and
`[](h = TRUE)`, or `Bound`.

Not claimed:

- `\AA` as an operator argument, or with tuple binders.
- A replayed `\AA` whose body nests a replayed ENABLED, WF or SF with their opt-ins. Those
  operands bind home variables, and the interaction with a replayed binder is not checked here.
- Refinement through hiding.

## Intact LiveHourClock

The fixture uses the pinned parser revision and checks all four downloaded
source hashes before parsing.

| Source at `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` | SHA-256 |
| --- | --- |
| [LiveHourClock.tla](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/Liveness/LiveHourClock.tla) | `d363d32fa6a20f7aa6b2590ba95e2a4ffd7849107423ae3bbc5ac96d10693064` |
| [HourClock.tla and Naturals.tla](tla-source-acceptance.md#inputs-and-library-contract) | Existing source acceptance pins |
| [TLCExt.tla](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/TLCExt.tla) | `6c3e7e54cf1b8a4d2d1c7a5fd088f06452edce68ec28d8be99392cc0037a5399` |

The registry parses the intact LiveHourClock and HourClock modules and
attests the two needed Naturals infix declarations from the parsed standard
module. TLC contributes an empty signature to this fixture. The parsed
TLCExt module attests a nullary `CounterExample` used to resolve and
level-check the original postcondition. The fixture does not admit a TLC
counterexample interpretation.

The fixture checks the original anonymous statement's shape. Lean proves
that the lowered `LSpec` entails the conjunction of `AlwaysTick`,
`AllTimes` and `TypeInvariance` over arbitrary tagged behaviors for every
fixed tagged adapter policy. The proof preserves the range 1 through 12
across updates and idle steps. It uses weak fairness to obtain a changing
tick after every starting time. On a suffix that avoids a given hour, each
tick would decrease the remaining distance around the clock and idle steps
would preserve it. Thus every hour recurs. `ClockSettles` lowers as a rigid
existential, and Lean proves that `LSpec` rules it out. Selecting
`PostCondition` reports the missing `CounterExample` interpretation.
[Fixture proof and admission checks](../../../tests/semantics/tla-temporal-source/LiveHourClock.lean)

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Examples
python3 -I tests/semantics/tla-temporal-source/check.py
make tla-import-check
```
