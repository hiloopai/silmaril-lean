# Alethe replay for constant-level TLA+ obligations

Start with an obligation from [`ProofFrontEnd.prepare`](tla-proof-front-end.md).

1. **Source reduction.** `TLA.Smt.admit` captures successful encoding of the
   obligation. `TLA.Smt.reduction model` uses `SoundReduction.ofList` to emit
   one backend obligation, the list of premises and the negated goal as
   `SE` trees. Backend validity is `Refutation.Unsat Resolution.Holds`.
   TLA+ supplies `valid_of_refutes` to prove the reduction for every data
   interpretation. [TLA+ encoder and reduction](../../../Silmaril/Logic/Temporal/TLA/Smt/Thms.lean)
2. **Certificate production.** Render `Problem.smtlib` with the existing
   S-expression writer and pass those bytes to an external proof-producing
   cvc5. Save its Alethe output. The solver and the renderer supply data to
   replay.
3. **Checked theorem.** `Alethe.readProof` translates the external output
   into candidate indexed proof lines. `Alethe.finish` checks those lines on
   the backend obligation's own assertions. `Alethe.finish_unsat` yields
   backend validity, which `SoundReduction.certify` lifts to
   `obligation.Valid model`. The example quotes the translated lines so the
   kernel can reduce replay directly. [Generic Alethe checker](../../../Silmaril/ProofFormats/Alethe/Thms.lean)
   · [Generic reduction API](../computability/verification-reductions.md)

The integration seam is the UNSAT proof for the emitted `List SE`.
A fixture can already combine `Alethe.finish_unsat` and `TLA.Smt.valid_of_refutes`
directly. With the generic reduction available, `certify` performs the same
composition for the generated family. Both routes use the same source,
solver input, trace and checked assertion list.

## Fragment and semantic bridge

The accepted formulas have binary conjunction and disjunction, negation,
Boolean literals, and equalities and disequalities between rigid constants,
natural numerals or Boolean literals. These are constructors of the lowered
`DataElab.Term`, with resolved declaration identities. Every preceding
module assumption, local `ASSUME … PROVE` hypothesis and the goal must be in
the fragment. Unsupported terms fail at the premise index or goal. Source
proof steps and citations are unrelated to this obligation-level check.

The encoder gives each distinct **ordered** operand pair one fresh Bool
symbol. Disequality negates the corresponding equality atom. It asserts
every premise and the negated goal. Under a source valuation, each atom
means equality of the two actual evaluated operands. The proof of
`valid_of_refutes` shows that the encoded formulas preserve truth in that
valuation. A derivation of the empty clause therefore closes the original
Lean obligation under its actual hypotheses. The Alethe check is the
repository's existing [propositional resolution checker](../formal-rows.md#alethe-a-propositional-fragment-with-real-cvc5-proofs-silmarilproofformatsalethe).

The Boolean abstraction gives the solver independent atoms. Equality symmetry,
transitivity, numeral distinctness, arithmetic, sets, quantifiers, and
temporal or action terms are outside the checked rules. Some valid inputs
in this profile can yield a satisfiable abstraction or a solver trace
outside the supported Alethe rules. The repository's typed fixed-signature
and packaged UFLIA APIs give richer SMT semantics. Reusing this replay path
for those problems requires a proved semantic translation and a checker for
the additional theory rules. [SMT semantics and profiles](logic-smt.md)

## Typed rigid equality

The rigid equality checker takes fixed declarations and assertion trees.
Each equality compares two declared nullary symbols of the same
uninterpreted sort. Its denotation uses the typed UFLIA model and the
existing ground equality atoms. Alethe `not_symm` takes one unit
disequality and yields its reversal as a unit clause. Alethe `trans` takes
exactly two ordered positive unit equalities `a = b`, `b = c` and yields
exactly the unit equality `a = c`. The checker validates each declaration,
the common sort and the directed endpoints. Both rules take no arguments.

Intermediate clauses may also contain equalities between Boolean terms. The
backend semantics `eval` reads an equality with a declared-constant operand
as typed equality (false across sorts or with an undeclared operand), and an
equality between two Boolean operands, terms that are not declared
constants, as equivalence. On the assertion fragment this is the previous
denotation (`holds_eq`). With it the checker also accepts `trans` over three
Boolean terms, `refl` for `(= t t)`, and `cong` under `not`, `and`, `or` and
binary `=`, with exactly one unit premise `(= aᵢ bᵢ)` per argument in order;
`=` needs Boolean arguments or four constants of one sort. It also accepts
the tautologies `equiv_pos1` and `equiv_pos2` over Boolean operands,
`rare_rewrite` with the string `"eq-refl"` and a term `t`, concluding
`(= (= t t) true)`, and `evaluate` for closed terms over `true`, `false`,
`not`, `and` and `or`. Rules whose conclusions mention the literal `true`
or `false` as an equality operand reject when that literal is a declared
constant. `locallySound` proves every rule against `eval`; nothing is
trusted or skipped, and any other rule or RARE rewrite name is refused.

`finish_unsat` yields `Refutation.Unsat` over the declared SMT models, and `checker` packages it
for `SoundReduction.certifyChecked`. [Backend](../../../Silmaril/Logic/Consequence/Resolution/RigidEquality/Thms.lean)
· [Alethe adapter](../../../Silmaril/ProofFormats/Alethe/RigidEquality/Defs.lean)

`TLA.Smt.RigidEquality.admit` accepts constant-level obligations from
`ProofFrontEnd.prepare`. The encoder walks the lowered premises in order
(preceding module assumptions, then local hypotheses), then the goal. It
assigns `r0`, `r1`, and so on by first occurrence of each resolved
declaration identity. The table determines the declarations, each equality
operand, and the interpretation of each solver symbol. Admission requires
the exact result of encoding the obligation, including its identity table.
The assertions are the encoded premises followed by the negated goal.

The admitted lowered fragment consists of equality and disequality between
two nullary rigid constants with declared identities, `TRUE` and `FALSE`,
negation, and binary conjunction and disjunction. Equality operands must be
rigid constants even inside a connective. Numerals, Boolean operands of
equality, sets, functions, flexible variables, membership, implication,
equivalence, quantifiers, and other lowered term constructors are rejected.
In particular, a source form that lowers to a junction node is outside this
profile. All admitted operands are assigned the same uninterpreted sort
`U`, whose carrier is the TLA+ value type at Lean's `Type` universe.

`preserves_assertions` proves truth equivalence for every premise in order
and for the negated goal under the model induced by any TLA+ valuation.
`valid_of_refutes` and `SoundReduction.certifyChecked` transport the typed
refutation back to `Obligation.Valid`. Replay supports the propositional
rules and the equality rules above. Longer equality chains can use
successive binary steps. Uninterpreted function congruence, other RARE
rewrites, subproofs and arithmetic rules remain outside the checker.
[Encoder and soundness](../../../Silmaril/Logic/Temporal/TLA/Smt/RigidEquality/Thms.lean)

The parsed `Symmetry.Swap` obligation regenerates the same disequality
reversal as `p4` using its emitted symbols. `Context.FromEither` exercises
the Boolean connectives with two named module assumptions and two local
hypotheses. The examples compare the emitted SMT-LIB forms with both pinned
inputs, read each trace against the emitted assertions, and kernel-check
the proof lines on those assertions. Regression checks cover source
renaming, removed hypotheses, and rejection of a reversed identity table
even when the emitted SMT assertion trees coincide.
[Examples](../../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Symmetry trace](../../../tests/alethe/cvc5-1.4.2/tla-symmetry.alethe)
· [Context trace](../../../tests/alethe/cvc5-1.4.2/tla-context.alethe)

`Transitivity.Chain` uses the module assumption `a = b` and the local
hypothesis `b = c` to prove `a = c`. The example reads the unchanged pinned
cvc5 trace and kernel-checks all of its 16 lines on the emitted assertions:
`equiv_pos2`, the rigid `trans` step `t1`, `refl`, `cong`, `rare_rewrite
"eq-refl"`, `evaluate`, Boolean `trans` and resolution down to the empty
clause. No line is selected, rewritten or supplied by the example. The
Alethe adapter reads proofs with `readData`, which keeps SMT-LIB string
literals apart from symbols. A string literal may only be a `:args`
element; the shared `readForms` used for SMT-LIB problems still rejects
quotes. Regressions cover a broken chain, extra arguments, swapped
premises, changed goals and hypotheses, the symbol `eq-refl` instead of the
string, an unknown rewrite name, a wrong rewrite argument, a string where a
term is expected, an unterminated string, wrong `equiv_pos2`, `refl` and
`evaluate` conclusions, reordered or missing `cong` premises, changed
resolution pivots and premises, and `trust`. With `--simplification=none`,
cvc5 instead emits a scoped transitivity lemma with `anchor`, `subproof`,
implication rules and reordering, which the reader still refuses.
[Example](../../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Pinned SMT-LIB forms](../../../tests/alethe/cvc5-1.4.2/tla-transitivity.smt2)
· [Full cvc5 trace](../../../tests/alethe/cvc5-1.4.2/tla-transitivity.alethe)

## Theory erasure to LRAT

The same admitted obligation can be closed without Alethe.
`(TLA.Smt.reduction model).comp Resolution.Erasure.reduction` emits one DIMACS
CNF for the encoded assertions. Each SMT atom `pᵢ` is one DIMACS variable, and
each connective node gets a Tseitin variable. Under a TLA+ valuation, the
induced assignment gives `pᵢ` the truth of its equality. It satisfies the CNF
whenever the premises hold and the goal fails. `SoundReduction.certifyChecked`
with `ATP.LRAT.checker` turns an accepted refutation into `Obligation.Valid`.

For `Disjunction.FromEither`, the CNF has 9 variables and 19 clauses. A
CaDiCaL 2.1.3 run on its DIMACS file supplied a 6-step LRAT refutation. The
kernel checks three things: the DIMACS fixture equals `Dimacs.write` of the
CNF it computes from the obligation, the refutation passes `LRAT.check` on that
CNF, and the composed reduction gives `fromEither`. The solver's verdict is not
used; an empty certificate is rejected.

The controls cover these cases:
- `C = 0` occurs three times and keeps one variable.
- Renaming one occurrence of `p2` apart gives a satisfiable abstraction that
  the certificate no longer refutes.
- A consistent renaming of the SMT atoms emits the same CNF, and so does a
  renaming of the TLA+ constants.
- The certificate is refused on these changed inputs and certificates:
  - a dropped goal clause
  - the obligation without its local hypothesis
  - a changed hint
  - a missing final step

`Transitivity.Chain` shows the limit of erasure. Its three equalities become
independent atoms. Making `a = b` and `b = c` true and `a = c` false satisfies
the erased CNF, so no certificate can refute it (`transitivity_no_certificate`).
The obligation is still valid through the typed rigid-equality path
(`RigidEquality.chain`). A satisfying assignment of the abstraction is not a
theory countermodel.
[Erasure](../../../Silmaril/Logic/Consequence/Resolution/Erasure/Thms.lean)
· [Example](../../../Silmaril/ProofFormats/TLA/Erasure/Examples.lean)
· [Fixtures and receipt](../../../tests/erasure/cadical-2.1.3/receipt.json)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Erasure.Examples
CADICAL=/path/to/cadical-rel-2.1.3/build/cadical scripts/erasure/check-fixtures.sh
```

## Typed integer obligations

`ProofFrontEnd.prepare` rejects `EXTENDS` and lowers with no primitives, and the
untyped erasure above reads `x < y` as an opaque atom. A separate, opt-in path
proves integer obligations. It does not change either of them.

1. **Source.** `Smt.Integer.Source.obligation` parses a module that extends only
   `Naturals` and `Integers`. It projects one `THEOREM … ASSUME … PROVE …`: each
   `NEW c \in S` becomes `CONSTANT c` and the hypothesis `c \in S`, and module
   `ASSUME`s before the theorem become hypotheses. The module is resolved
   against `IntegerSource.inputs`, the signatures attested against the pinned
   standard modules, and lowered by `IntegerSource.lowerState`. This stage is
   compiled code; the example quotes its output.
2. **Typing and encoding.** `Smt.Integer.encode` reads the typing context only
   from hypotheses of the exact form `c \in Int` (the pinned `Integers` member)
   or `c \in BOOLEAN`, by binding identity. It refuses untyped or wrongly typed
   constants, flexible variables, and every operator except the pinned `+`,
   binary `-`, `<`, `\leq`, `>` and `\geq`, integer `=`/`#`, and the Boolean
   connectives. The result is a ground UFLIA problem: the encoded non-domain
   hypotheses and the negated goal.
3. **Transport.** For one tagged-value `Policy`, `Obligation.Valid` says that every
   valuation satisfying the hypotheses satisfies the goal. Under the domain
   hypotheses, `eval_int` and `eval_bool` show that each admitted term has the
   tagged value of its encoding in `model`. `valid_of_unsat` follows for every
   policy. No unspecified arithmetic is used, because every admitted operation is
   applied to integers.
4. **Checking.** `Input.valid_of_lrat` composes `clausifiedReduction` with
   `DPLLT.Mixed.clausifiedReduction` and checks it with
   `Mixed.checker (Arith.checker leafKey)`. The kernel computes the direct
   Tseitin CNF, checks the Farkas certificates of the proposed lemmas over its
   atom table, and checks an LRAT refutation of the exact strengthened CNF.

The example `IntegralGap.Gap` is
`ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN, x < y \/ flag, y < x + 1 \/ flag PROVE flag`.
The lemma `¬(x < y) ∨ ¬(y < x + 1)` has Farkas weights `[1, 1]`, and one RUP step
refutes the strengthened CNF. `gap` holds in every policy. The controls are:

- The Boolean abstraction is satisfiable, so no LRAT proof is accepted
  without the lemma (`erased_rejects`). The lemma needs integrality.
- Altered weights and hints are rejected. `¬(x < y)` alone has no certificate.
- `y < x + 2` keeps the same CNF, but the lemma has no certificate
  (`widened_rejects`). `x <= y` rejects the weights. Dropping
  `y < x + 1 \/ flag` changes the CNF, and the refutation fails.
- These are refused by the encoder: `x \in Nat`, `x \in {0, 1}`, a look-alike
  `CONSTANT Int`, `flag` used as an integer, `*`, and the `<` application
  relabelled with the pinned identity of `\div`.

Limits: certificates are supplied, and no solver is run. The source projection
handles a single `ASSUME … PROVE` theorem with plain hypotheses and does not read
its proof; the next section reads one `BY ONLY` leaf. It is not the shared proof
front end, so `USE` and proof steps are not checked here. The fragment has no multiplication, division,
`Nat` domains, or Boolean equality.
[Typed encoding](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Thms.lean)
· [Source projection](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Defs.lean)
· [Example](../../../Silmaril/ProofFormats/TLA/Integer/Examples.lean)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Audits
```

## Scoped `BY ONLY` leaves of integer theorems

The typed path above ignores the theorem's proof: every hypothesis is a premise. An
opt-in seam certifies one proof leaf instead, from exactly the facts that leaf may
use. The default `prepare` and the unscoped path are unchanged.

**Audit.** `ProofFrontEnd` already scopes citations, labels, `USE`/`HIDE` and
`ONLY`, but its `Names`, `Scope` and `resolveLeaf` are private. They are tied to a
projection that rejects `EXTENDS` and lowers with `noPrimitives`, so `<` and `+`
from `Integers` never reach them. The scoping *rules* do not depend on that
projection, so both clients take them from one module,
[`LeafScope`](#shared-leaf-scoping) (below), rather than restating them:

- TLA+2 §7.4.1: the hypotheses of a named theorem are usable only by citation, as
  `T!lab` for a whole-hypothesis label `lab :: e`. Unlabelled hypotheses cannot be
  cited.
- TLA+2 §7.2.2: `BY ONLY` uses just the cited facts and the declaration domains.
  §7.3 keeps the domain formulas of `NEW` declarations usable under `ONLY`. Pinned
  tlapm does the same: its `Forget` hides facts, not declaration domains
  ([tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L200)).
  `ProofFrontEnd` uses the same rule for `NEW`, `TAKE` and `PICK` domains (see
  [the proof front end](tla-proof-front-end.md#suffices-assume-new-steps)).
- Without `ONLY`, tlapm also uses the theorem's hypotheses and facts made usable by
  `USE`. This seam does not read plain `BY`. The profiled client reads it only in a
  `SUFFICES F` justification, with fewer facts than tlapm
  ([lowering profiles](#lowering-profiles-of-the-shared-front-end)).

**Two contexts.** The *syntactic domain context* of a theorem is every constant it
can name: module `CONSTANT`s and its `NEW` declarations. Resolution and level
checking need all of it. The *usable fact context* of a leaf is the list of
formulas it may assume: the cited facts, plus the `NEW` domain formulas. Typing is
inferred from the usable fact context only. A constant whose only `c \in Int` is
an uncited hypothesis or assumption has no sort, and the leaf is refused.

1. **Source.** `Smt.Integer.Source.Leaf.leaf` uses the projection of
   `Source.obligation` and tags each fact with its `LeafScope.Origin`: a `NEW` domain,
   a hypothesis with its label, or a preceding module assumption with its name. It
   reads one proof: a single `BY ONLY f₁, …, fₙ` without `DEF`. Each `fᵢ` must be
   `T!lab` or a name, read and classified by `LeafScope.Name.ofCitation` and
   `LeafScope.Citation.ofName`. The front end reports every other form as `Unresolved` and
   never treats it as evidence:
   - a missing proof, `OMITTED`, `OBVIOUS`, plain `BY` or a structured proof;
   - `DEF`;
   - a citation of a theorem (this seam proves no other statement);
   - an operator definition, `INSTANCE`, `RECURSIVE` or `USE`/`HIDE` before the
     theorem. Lowering expands definitions, so one in scope would be unfolded
     whether or not the leaf names it.

   This stage is compiled code, and the example quotes its output.
2. **Selection (kernel).** `ByOnly.check` (`LeafScope.checkCitations`) requires
   each citation to name exactly one fact of the theorem, so a misspelt label,
   another theorem's label or an unknown assumption is an error. It is not a
   smaller context. `ByOnly.usable` (`LeafScope.usableFacts` with `ONLY`) filters
   the context, in source order, to the domain formulas and the cited facts. `ByOnly.obligation` is that list with the goal.
3. **Binding and checking.** `Leaf.Certificate leaf` holds an `Integer.Input` and
   a proof that its admitted obligation is `leaf.obligation`.
   `Certificate.valid_of_lrat` takes the same evidence as `Input.valid_of_lrat`
   and proves `ByOnly.Valid`: the usable facts entail the goal in every policy.
   `ByOnly.valid_statement` weakens this to the theorem's own judgment, because
   the usable facts are a sublist of its context. `Leaf.mixedReduction` is the
   composed `SoundReduction`.

The example `ScopedGap.Gap` extends `Integers`. It has `CONSTANT d` and the module
assumptions `Width == d \in Int`, `Small == d <= 1` and `Spare == d = 0`. Its
hypotheses are `NEW x \in Int`, `NEW y \in Int`, `NEW flag \in BOOLEAN`,
`Lower :: x < y \/ flag`, `Upper :: y < x + d \/ flag`, `Noise :: x * y # 7` and
`x = y`, and it proves `flag` `BY ONLY Gap!Lower, Gap!Upper, Width, Small`.

- **Usable context.** The kernel computes it as `Width`, `Small`, the three
  domains, `Lower` and `Upper`. `Spare`, `Noise` and `x = y` are dropped.
- **Certificate.** The lemma `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)` has Farkas
  weights `[1, 1, 1]` and needs integrality. One RUP step refutes the
  strengthened CNF.
- **Results.** `leaf_valid` and `gap` hold in every policy. The unscoped path
  refuses the whole theorem because `Noise` uses `*`.

The controls are all kernel-checked:

- **Citations.** `Gap!Uper` (a missing label), `Other!Upper`, `Smal` and the
  theorem's own name are unresolved.
- **Typing.** Dropping `Width` leaves `d` untyped, so `Small` is refused. Citing
  `Gap!Noise` brings `*` into the usable context, which the encoder refuses.
- **Satisfiable abstraction.** The leaf's Boolean abstraction is satisfiable
  (`erased_rejects`).
- **Wrong binding.** The leaf's certificate cannot be bound to the leaf without
  `Gap!Lower` (`weaker_unbound`) or with `y < x + d + 1` (`widened_unbound`). The
  latter keeps the CNF, but its lemma has no certificate (`widened_rejects`).
  Neither the whole-theorem obligation (`unscoped_unbound`) nor `IntegralGap`'s
  input (`integralGap_unbound`) is the leaf's obligation.
- **Unresolved proofs.** The front end leaves these unresolved: `OMITTED`,
  `OBVIOUS`, a missing proof, plain `BY`, `DEF`, a `<1> QED` proof, a cited
  earlier theorem (`Bounded`; any theorem citation), and an operator definition
  or `USE` before the theorem.

Limits: the seam handles one `BY ONLY` leaf of a named `ASSUME … PROVE` theorem.
It covers no `USE`/`HIDE` and no proof steps (labelled assertion steps are certified through
the shared front end, [below](#lowering-profiles-of-the-shared-front-end), as is a named or
unnamed `SUFFICES F`, a named or unnamed `SUFFICES ASSUME H PROVE F`, a named `CASE` and a named or unnamed
`HAVE`), other `SUFFICES` forms, unnamed `CASE`, `DEF` or
definitions in scope. The scoping rules are shared (next section), and the same leaf can
also be resolved by `ProofFrontEnd` itself under the integer lowering profile
([below](#lowering-profiles-of-the-shared-front-end)). Certificates are supplied. The
semantics is the tagged-value `Policy` interpretation, as above.
[Leaf seam](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Leaf/Thms.lean)
· [Leaf front end](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Leaf/Defs.lean)
· [Example](../../../Silmaril/ProofFormats/TLA/Integer/Leaf/Examples.lean)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Leaf.Audits
```

## Shared leaf scoping

[`LeafScope`](../../../Silmaril/Logic/Temporal/TLA/LeafScope/Defs.lean) holds the
rules that decide which facts a leaf may use. It has no term language and reads
no syntax beyond fact names. `ProofFrontEnd` and the integer `BY ONLY` adapter both
use it, and a future backend can too:

| Rule | `LeafScope` | `ProofFrontEnd` | Integer leaf |
| --- | --- | --- | --- |
| Citation names (`f`, `P!…!Q`, `<n>l`; anything else refused) | `Name.ofCitation` | `Names.fact` | `Source.Leaf.citations` |
| `T!lab` names only a labelled hypothesis of the theorem being proved | `citesHypothesis` | `Names.fact` | `Citation.names` |
| A citation names exactly one fact | `lookupUnique`, `checkCitations` | hypothesis citations | `ByOnly.check` |
| Domains survive `ONLY`; facts that must be cited need a citation; `USE`d facts and `PICK` bodies are dropped by `ONLY` | `Retention`, `usable` | `Scope.usable` (`select`) | `ByOnly.usable` (`usableFacts`) |

[`Thms`](../../../Silmaril/Logic/Temporal/TLA/LeafScope/Thms.lean) proves what
the rules guarantee. Selection never adds a premise (`usableFacts_sublist`,
`mem_select`). Under `ONLY`, every kept fact is cited or is a declaration domain
(`mem_usableFacts_only`, `mem_select_only`). `T!lab` names only the theorem's own
labelled hypothesis (`names_hypothesis`). A checked citation list names exactly
one fact per citation (`checkCitations_ok`).

`ProofFrontEnd` behaves as before. Its fact order (citations, then `USE`d facts,
then `PICK` bodies, then domains) and its diagnostics are unchanged, and so is its
reading of plain `BY` (citations plus `USE`d facts). Module assumptions are still
not implicitly usable, unlike tlapm. Its example suite runs unchanged.

[The two-client example](../../../Silmaril/ProofFormats/TLA/LeafScope/Examples.lean)
reads one module, `SharedScope`, in both profiles. It has no `EXTENDS` and only
Boolean constants, and its leaf is `BY ONLY Keep!Held, Kind`:

- `prepare` keeps `Keep!Held` and `Kind`. The integer leaf keeps `Kind` and
  `Held`. Both drop `Spare`, `Noise` and the unlabelled hypothesis.
- Both refuse `Keep!Hld`, `Other!Held`, `Kid` and `Keep!1`.
- The integer path certifies the leaf from those facts (`leaf_valid`, `keep`).
- With `BY ONLY Keep!Held` alone, the exact checker still certifies the leaf.
  The integer path refuses it: `p` has no sort in the scoped context, and `Kind`
  is not borrowed from the module.

**Configuration gap.** The integer adapter's own projection remains. The next section adds
an opt-in lowering profile, so `ProofFrontEnd` itself can resolve the integer leaf.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.LeafScope.Audits
```

## Lowering profiles of the shared front end

**Audit of the configuration gap.** Before this profile, the integer leaf could not use
`ProofFrontEnd`, for three reasons. `project` threw `.imports` on any `EXTENDS`, and it refused
theorem-level `NEW` as `unsupportedStatement`. `prepare` also lowers every statement into
`CheckedExpr noPrimitives`, so `<`, `+` and `Int` from `Integers` have no lowering. The
`Context`, `Obligation` and exact checker are all typed at `noPrimitives`. Making them generic
would change the default API and the exact checker. The profile is therefore a separate,
additive entry point that reuses the private projection and scoping code. It does not
parameterise `prepare`.

**The profile.** `ProofFrontEnd.LoweringProfile α` names the modules `EXTENDS` may use (an
import map to pinned module identities), their signature inputs, the resolver profile, and a
lowering of each projected nullary definition into the backend's terms `α`, which also checks
its level. `ProofFrontEnd.prepareLeafWith profile source T` resolves the proof leaf of theorem
`T`:

- **Projection.** It projects only the units up to and including `T`. Only `T` may declare
  `NEW c \in S`. Each such declaration becomes `CONSTANT c` and the domain formula
  `c \in S` at its position, so the constant is visible only to the rest of `T`. A `NEW`
  in any other theorem stays `unsupportedStatement`. A `NEW` that shadows a module
  constant is a resolution error.
- **Resolution.** The leaf goes through `prepare`'s own `Names`, `Scope.apply` (module
  `USE`/`HIDE`) and `resolveLeaf`. The domain formulas are `Scope.domains`, so `ONLY`
  keeps them and no citation can name them. Citation diagnostics are those of `prepare`
  (`hypothesisNotInScope`, `factNotInScope`, `definitionNotInScope`, …).
- **Refusals.** The profile has no folded view of definitions, so it refuses an operator
  definition before `T` (`definitionInScope`) rather than unfolding it. It also refuses a
  structured proof of `T` (`structuredProof`; `prepareProofWith` below resolves some), and
  `INSTANCE` and `RECURSIVE` as `prepare` does.
- **Earlier theorems.** These are names only, cited as `FactRef.theoremDecl`. Their proofs
  are not resolved and their statements are not lowered.
- **Result.** `ProfiledLeaf α` holds `T`'s context in source order, with each fact's
  `FactRef`, `LeafScope.Origin` and lowered formula. It also holds the goal, the leaf status
  and the usable facts `Scope.usable` selected. It is data and certifies nothing.

`prepare`, `prepareWithView` and `prepareWithInstances` are unchanged: `project`'s new
parameters default to no `EXTENDS` and no `NEW`, and the full example suite and every
downstream module build unchanged.

**The integer client.** [`Smt.Integer.Profile`](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Profile/Defs.lean)
supplies `profile`: the pinned `Naturals`/`Integers` import map, `IntegerSource.inputs` and
`IntegerSource.lowerState`. The front end's output is compiled and quoted. The kernel then
evaluates `toLeaf`, which:

1. accepts only `BY ONLY` without `DEF`. Every other status is `Error.status`;
2. maps each citation to a `LeafScope.Citation`. A citation of anything but `T`'s labelled
   hypotheses and named assumptions, such as an earlier theorem, is `Error.citation`;
3. checks that the front end's usable facts are exactly those of `LeafScope.usableFacts`
   (`Error.selection` otherwise);
4. returns the `Leaf.ByOnly`.

From there, typing, encoding and the certificate binding are the leaf seam's:
`ByOnly.obligation` holds only the usable facts, and a `Leaf.Certificate` is bound to exactly
that obligation.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/Profile/Examples.lean) runs
`ScopedGap` through the profile:

- **Resolution.** The front end keeps the four citations and the domain formulas of `x`,
  `y` and `flag`. The kernel converts the result, and the typed leaf equals the one the
  bridge's own projection produces (`same_leaf`).
- **Certificate.** The kernel types `d` from the cited `Width`, recomputes the CNF, and
  checks a certificate bound to this leaf's obligation (`leaf_valid`, `gap`).
- **Default profile.** The default `prepare` still refuses the module (`EXTENDS`), and
  without `EXTENDS` it still refuses the `NEW`.

The controls are:

- **Front end.** An unpinned `EXTENDS`, `Gap!Uper`, `Other!Upper`, `Smal`, the theorem's own
  name, `DEF`, a definition in scope, a `<1> QED` proof, a `NEW` in an earlier theorem, and a
  `NEW` shadowing `d`.
- **Adapter.** `OMITTED`, `OBVIOUS`, a missing proof, plain `BY`, and a cited earlier
  theorem.
- **Scope.** A module `USE Spare` is dropped by `ONLY` (the same usable facts). With plain
  `BY` it is kept, and the adapter refuses the leaf.
- **Typing and binding.** Without `Width`, `d` has no sort. Without `Gap!Lower`, the leaf has
  six usable facts and the certificate is not bound to it (`weaker_unbound`).

**Structured proofs under a profile.** `ProofFrontEnd.prepareProofWith profile source T`
extends `prepareLeafWith` to a proof of labelled assertion steps, nested to any depth, with
`USE`/`HIDE` steps and a `QED` leaf. Projection, `T`'s context, the `NEW` domains, citations
and the `ONLY` rule are unchanged. Each step's formula is lowered by the profile. Step names
are scoped by `prepare`'s own `Names.visible`, `Scope.apply` and `resolveLeaf`:

- a leaf of a step's proof can cite the earlier steps of enclosing blocks, but not the step;
- the rest of the block can cite the step, but not the steps inside its proof;
- a `USE` inside a step's proof does not reach the rest of the block.

The result, `ProfiledTheorem α`, holds `T`'s context, the goal and a `ProfiledProof α` tree:
leaves with their status and usable facts, and steps with their name, lowered formula, proof
and rest. Any other step is `unsupportedStep`. A leaf proof gives one leaf with the status
and usable facts of `prepareLeafWith`. `prepareLeafWith` still refuses structured proofs, and
both share one private core (`prepareTheoremWith`).

`LeafScope` gains a step origin and citation: `Origin.step level label` must be cited
(`Retention.citation`), and `Citation.step level label` names only that step (`names_step`).
The integer bridge's own projection still refuses step citations (`Citation.ofName`).

[`Smt.Integer.Steps`](../../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Steps/Defs.lean) is the
backend representation: a `Tree` over a `Leaf.Statement`, made of `BY ONLY` leaves and
labelled steps. `Tree.leaves` lists each leaf as a `Leaf.ByOnly` over its own scope. In a
step's proof, that scope is the statement's context, with the step's formula as the goal.
After the step, the formula is a further fact with `Origin.step`. The cut rule
`Tree.valid_of_leaves` (`Thms`) proves the statement from the validity of every leaf,
including the leaves of each step's proof. Certifying a later leaf that cites a step never
establishes the step. `Proof.valid_of_evidence` takes a bound `Leaf.Certificate`, accepted
lemmas and an LRAT refutation for each leaf. `Profile.toProof` is the kernel-evaluated
adapter. It checks every leaf with the same `checkLeaf` as `toLeaf` (`BY ONLY` without `DEF`;
citations resolved in that leaf's scope; selection equal to `LeafScope.usableFacts`) and
returns the `Steps.Proof`.

[The structured example](../../../Silmaril/ProofFormats/TLA/Integer/Steps/Examples.lean) proves
`ScopedGap.Gap` with `<1>1. x + 1 <= y \/ flag BY ONLY Gap!Lower` and
`<1> QED BY ONLY <1>1, Gap!Upper, Width, Small`:

- **Resolution.** The step leaf keeps `Gap!Lower` and the three domains. The `QED` leaf keeps
  `<1>1`, `Gap!Upper`, `Width`, `Small` and the domains. The kernel converts the result. The
  `QED` leaf's last fact is the step leaf's goal.
- **Certificates.** The step leaf types only `x`, `y` and `flag`, and its lemma
  `x < y ⇒ x + 1 ≤ y` needs integrality. The `QED` leaf's lemma is the integral gap over
  `x + 1 ≤ y`. Both certificates are bound to their leaves (`step_valid`, `qed_valid`).
- **Theorem.** `gap` proves the theorem by the cut rule. Its statement is that of
  `Integer.Leaf.Examples` (`same_statement`).

The controls are:

- **The step is used only when cited.** Without `<1>1` at `QED`, the step is not a usable
  fact, and the certificate is not bound (`uncited_unbound`).
- **The step is used only when established.** A missing step `<1>2` is refused
  (`stepNotInScope`). An `OMITTED`, `OBVIOUS` or missing step proof is refused by the adapter
  (`Error.status`), not assumed.
- **Changed intermediate.** With `x + 2 <= y`, both leaves change, and neither certificate is
  bound (`changed_step_unbound`, `changed_qed_unbound`).
- **Scope.** The step is out of scope in its own proof, and a nested `<2>1` is out of scope
  at `QED`. In a nested proof, each leaf's scope has exactly the steps it can see. A `USE
  Spare` inside the step's proof does not reach `QED`, while one in the block does.
- **Defaults.** `prepareLeafWith` still refuses the structured proof. The leaf proof resolves
  to the leaf and the typed leaf of `Integer.Profile.Examples`. `SUFFICES ASSUME NEW … PROVE`
  is `unsupportedStep` (`SUFFICES ASSUME H PROVE F` is read since the sequent section below).

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Steps.Audits
```

**Unnamed `SUFFICES F` under a profile.** `prepareProofWith` also resolves an unnamed
`<n> SUFFICES F` for a formula `F`, with the scoping `prepare` gives it
([SUFFICES formula steps](tla-proof-front-end.md#suffices-formula-steps); TLA+2 §7.4.4, tlapm
`Suffices` in `Proof.Gen`). The step's proof, its justification, proves the current goal with
`F` as a further usable fact (`FactRef.sufficient`). No citation names that fact and `ONLY`
drops it. The rest of the block proves `F` from the scope before the step, where `F` is not a
fact. `ProfiledProof.sufficesFormula` holds the lowered `F`, the justification and the rest.

Only this form was added at first. A named `SUFFICES F` was added later, after an audit of
what its name denotes ([below](#named-suffices)), then a named `SUFFICES ASSUME H PROVE F`
with one ordinary assumption ([below](#named-sequent-suffices)), and then with several
([below](#sequent-assumptions)); every other named `SUFFICES` is still refused by the
projection (`unsupportedSuffices`).
`SUFFICES ASSUME NEW` declares a constant, so it stays `unsupportedStep`.
`SUFFICES ASSUME H PROVE F`, which makes `H` a fact of the rest of the block, was added later
(see the sequent section below).

- **`LeafScope`.** `Origin.sufficient` has `Retention.context`: it is usable unless `ONLY`. No
  citation names it (`not_names_sufficient`).
- **Backend.** `Steps.Tree.suffices F justification rest`. Its justification's leaves have the
  scope `assuming s F` (the context, then `F` with `Origin.sufficient`) and the current goal.
  The leaves of the rest have the scope `asserting s F` (the context, with `F` as the goal).
  The cut `Steps.Statement.valid_of_suffices` takes both, so `F` is never assumed. It is used
  by `Tree.valid_of_leaves`, which now covers both kinds of step.
- **Adapter.** `Profile.toTree` checks the justification's leaves with `checkLeaf` against the
  context followed by `F` (`FactRef.sufficient`, `Origin.sufficient`), and the rest against
  the context.

Under `BY ONLY`, which is all the integer client accepts, a justification therefore proves
the goal from its cited facts alone. The step still changes the goal of the rest of the block
to `F`, and the cut requires both proofs. A plain-`BY` client would see `F` through the same
scope.

[The `SUFFICES` example](../../../Silmaril/ProofFormats/TLA/Integer/Suffices/Examples.lean)
proves `ScopedGap.Gap` (goal `flag`) with:

```
<1> SUFFICES x + 1 <= y \/ flag
  BY ONLY Gap!Lower, Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

- **Resolution.** The justification's leaf has `F` as its last fact, with `Origin.sufficient`.
  Its usable facts, and so its obligation, are those of the leaf proof
  (`justification_obligation`). The `QED` leaf proves `F` from the theorem's context. It is
  exactly the step leaf of `Integer.Steps.Examples` (`continuation_eq`).
- **Certificates.** The justification has its own certificate: the integral gap, re-derived
  over its atoms (`justification_valid`). `QED` reuses the step certificate of
  `Integer.Steps.Examples` (`continuation_valid`).
- **Theorem.** `gap` proves the theorem by the cut. It is the theorem of
  `Integer.Leaf.Examples` (`same_statement`).

The controls are:

- **Changed goal.** `QED`'s goal is `F`, so the certificate of `flag` is not bound to it
  (`goal_unbound`).
- **Changed intermediate.** With `x + 2 <= y \/ flag`, `QED` changes and the step certificate
  is not bound to it (`changed_continuation_unbound`). The justification's obligation is
  unchanged, because `F` is not usable there.
- **Uncited fact.** A justification without `Gap!Lower` would need `F`, which `BY ONLY` drops.
  The certificate that uses `F` as a fact is not bound to it (`uncited_unbound`). With plain
  `BY`, `F` is usable (`FactRef.sufficient`), and the adapter refuses the leaf.
- **Bad justification or continuation.** An `OMITTED`, `OBVIOUS` or missing justification,
  and an `OMITTED` or `OBVIOUS` `QED`, are refused (`Error.status`).
- **Scope and leakage.**
  - Citing `<1>1` in the justification gives `stepNotInScope`, and so does citing the name of a
    named `SUFFICES F` at `QED`.
  - A step of the justification's proof is out of scope at `QED`.
  - A `USE` inside the justification does not reach `QED`, while one in the block does.
  - A nested `SUFFICES` assertion is a fact of its own justification only.
  - An earlier step is in scope in both parts.
- **Defaults.** `prepareLeafWith` still refuses the structured proof.
  `SUFFICES ASSUME NEW … PROVE` and `PICK` are still `unsupportedStep` (named `CASE` is read
  since the `CASE` section below).

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Suffices.Audits
```

<a id="plain-suffices"></a>
**Plain `BY` in a `SUFFICES` justification.** In the justification of an unnamed
`SUFFICES F`, `F` is usable unless `ONLY` (TLA+2 §7.4.4; tlapm `use_assertion ~suffices:true`
in `Proof.Gen`). Plain `BY f₁, …, fₙ` there uses `F` without naming it, and
`BY ONLY f₁, …, fₙ` drops it. The integer client now reads that plain leaf, and only that one.

- **Reference audit.** TLA+2 §7.3 and tlapm make more facts usable under plain `BY`: the
  theorem's hypotheses, module assumptions and `USE`d facts. The shared front end
  (`resolveLeaf`) keeps hypotheses and module assumptions out unless they are cited. It keeps
  `USE`d facts ([the proof front end](tla-proof-front-end.md)). It requires at least one fact
  or `DEF` after `BY`, as the TLA+2 grammar does. Bare `OBVIOUS` is a different leaf: it cites
  nothing, and `ONLY` cannot apply to it. Both see `F` in the reference. The client reads
  plain `BY` and refuses `OBVIOUS`.
- **Policy.** `LeafScope.LeafPolicy` says which leaves a client reads. `BY ONLY` is always
  read. Plain `BY` is read only at a leaf whose scope has a fact of an origin the policy names.
  `LeafPolicy.byOnly` names none and is every client's default (`reads_byOnly`).
  `LeafPolicy.sufficient` names `Origin.sufficient` (`reads_sufficient`). Without `ONLY`, the
  shared `usableFacts` keeps only cited facts, declaration domains and `SUFFICES` assertions
  (`mem_usableFacts_plain`). It never keeps an uncited hypothesis, assumption or step.
- **Leaf.** `Leaf.Scoped` is a leaf with its `ONLY` flag. Its usable facts, citation check,
  obligation, judgment and `Scoped.Certificate` are those of `ByOnly` with that flag.
  `ByOnly.toScoped` has the same usable facts, obligation and judgment, by `rfl`.
  `Certificate.toScoped` carries a `BY ONLY` certificate over. `ByOnly` and its API are
  unchanged.
- **Tree.** `Steps.Tree.plain` is a plain leaf. `Tree.scoped` lists each leaf with its own
  selection, and `Tree.valid_of_scoped` and `Proof.valid_of_scopedEvidence` are the cut rules
  over it. `Tree.leaves` and `Proof.valid_of_evidence` are unchanged. They read a plain leaf as
  `BY ONLY`, which has fewer facts and so is a stronger obligation. That reading is still
  sound, but evidence for the plain leaf goes through `Tree.scoped`.
- **Adapter.** `Profile.checkLeafWith policy` reads a `byFacts only cited []` leaf when
  `policy.reads only` holds for the origins of its scope. It checks that the front end's usable
  facts are exactly `usableFacts` for that `ONLY` flag. `toTreeWith` and `toProofWith` build
  the tree. `checkLeaf`, `toTree` and `toProof` are the `LeafPolicy.byOnly` instances, so the
  default still refuses plain `BY` with `Error.status`.
- **Divergence.** A plain leaf whose front-end selection has a `USE`d fact has a fact the
  kernel's selection lacks, so it is refused (`Error.selection`), not weakened. Wherever it is
  admitted, the client's obligation has a subset of tlapm's facts. A certificate for it
  therefore proves the reference reading too.

[The plain-`BY` example](../../../Silmaril/ProofFormats/TLA/Integer/PlainSuffices/Examples.lean)
proves `ScopedGap.Gap` with:

```
<1> SUFFICES x + 1 <= y \/ flag
  BY Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

The justification does not cite `Gap!Lower`, so it needs `F`. Its usable facts are `Width`,
`Small`, the three `NEW` domains, `Gap!Upper` and `F` (`justification_usable`). Its obligation
is that of the `Integer.Steps.Examples` `QED` leaf, with `F` in place of `<1>1`
(`justification_obligation`). It has its own bound certificate (`justification_valid`). `QED`
is the step leaf of that example and reuses its certificate (`continuation_eq`). `gap` proves
the theorem from evidence for both leaves (`evidence`, `Steps.Proof.valid_of_scopedEvidence`).

The controls are:

- **`BY ONLY`.** The paired `BY ONLY Gap!Upper, Width, Small` drops `F`, and the certificate is
  not bound to it (`only_unbound`). On `BY ONLY` proofs, the policy gives the same obligations
  as the default.
- **Defaults.** `Profile.toProof` still refuses the plain leaf with `Error.status`. The checks
  of the `Steps` and `Suffices` examples are unchanged.
- **Leakage.**
  - A plain `QED` after the step is refused, because `F` is not in its scope.
  - In a `SUFFICES` nested in a step's proof, only its justification sees its `F`. Plain `BY`
    is refused at its `QED` and at the enclosing `QED`.
  - A step inside the justification sees `F`, and so does that block's `QED`.
- **Uncited facts.** `Gap!Lower`, `Noise`, the unlabelled hypothesis and `Spare` are not usable.
- **`USE`/`HIDE`.** `USE Spare` before the step or inside the justification is refused
  (`Error.selection`). `HIDE Spare` after the `USE` gives back the same leaf. Under `BY ONLY`,
  the `USE`d fact is dropped and the leaf is read.
- **Changed intermediate.** With `x + 2 <= y \/ flag`, the justification changes and the
  certificate is not bound to it (`changed_unbound`).
- **Missing evidence.** These are refused (`Error.status`):
  - `OMITTED`, missing and bare `OBVIOUS` justifications;
  - `OMITTED` and missing `QED`s.
- **Other forms.** The front end refuses these:
  - `DEF` (`definitionNotInScope`; the profile admits no definitions);
  - a named `SUFFICES ASSUME NEW … PROVE` (`unsupportedSuffices`); a named `SUFFICES F` is
    resolved, and `LeafPolicy.sufficient` refuses its plain justification (`Error.status`);
  - `SUFFICES ASSUME NEW … PROVE` (`unsupportedStep`);
  - a boxed `SUFFICES [](…)` (`actionOrTemporal`).

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Audits
```

<a id="suffices-sequent"></a>
**`SUFFICES ASSUME H PROVE F`.** The integer client reads an unnamed
`SUFFICES ASSUME H PROVE F` with one ordinary assumption `H`: no `NEW`, no label, no box and
no `DEF`.

- **Reference audit.**
  - TLA+2 §7.4.4 and tlapm `Proof.Gen`
    ([`use_assertion`, `prove_assertion`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L211),
    [`Suffices`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L350-L358)):
    in the step's proof, the whole judgment `ASSUME H PROVE F` is a usable fact, and `H` is
    not. In the rest of the block, the goal is `F` and `H` is a usable fact (visible because
    the step is unnamed). No citation names either, so `ONLY` drops both. Neither reaches an
    enclosing block.
  - tlapm's SMT back end prints a sequent fact with one visible hypothesis as `(=> H F)`
    ([`smtlib.ml`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/backend/smtlib.ml#L268-L279)).
  - The shared front end already scoped this form for the exact checker (`resolveProof`).
    `prepareProofWith` now scopes it the same way (`ProfiledProof.sufficesSequent`). It
    returns `H` and `F` lowered separately, not a lowered sequent.
- **The conditional versus `H`.** The judgment `ASSUME H PROVE F` is not the formula `H => F`.
  In the tagged semantics, `=>` with a non-Boolean `H` is unspecified. The kernel builds the
  formula itself (`Steps.conditional`). It uses it as a fact of the justification only where
  `H` is decided: `H` is a Boolean formula of the typed fragment over the typing context
  before the step (`Steps.decides`). In every valuation of that context, `H` is then a
  Boolean, so `H => F` holds as soon as `F` follows from `H`.
- **Cut.** `Steps.Tree.sufficesSequent` is the new rule. Its justification is checked over
  the context and `H => F` (`Origin.sufficient`). Its continuation is checked over the context
  and `H` (`Origin.assumed`), with goal `F`. `Steps.Statement.valid_of_sufficesSequent` proves
  the goal from both. It proves the conditional from the continuation's judgment, so the
  conditional is derived in Lean, not trusted from elaborated source. Where `H` is not decided,
  `assumingSequent` leaves the conditional out. That only strengthens the justification, so
  `Tree.valid_of_leaves` and `Tree.valid_of_scoped` keep their statements.
- **Adapter.** `Profile.toTreeWith` builds the same scopes and refuses an undecided `H`
  (`Error.premise`) rather than weakening. `LeafScope.LeafPolicy.sequent` reads plain `BY` in
  a scope with a `SUFFICES` assertion or an `.assumed` fact (`reads_sequent`).
  `LeafPolicy.sufficient` reads only the justification, and the default reads neither.
  `mem_usableFacts_plain` now also lists `.assumed`, which no citation names
  (`not_names_assumed`).
- **Not touched.** `ByOnly`, the direct encoder, Alethe, `SoundReduction` and the exact
  checker. The `BY ONLY` reading of every existing example is unchanged.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/SequentSuffices/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1> SUFFICES ASSUME x < y PROVE flag
  BY Gap!Lower
<1> QED BY Gap!Upper, Width, Small
```

The justification needs the conditional: `Gap!Lower` alone does not give `flag`. With the
conditional it does, by cases, from a propositional LRAT refutation. `QED` needs `H`: without
`x < y`, `x = y = 0, d = 1` is a countermodel. With it, one integer lemma (Farkas `1, 1, 1`)
closes the leaf. `gap` proves the theorem by the cut from evidence for both leaves.

The controls are:

- **Policies.** The default refuses the plain justification. `LeafPolicy.sufficient` refuses
  the plain `QED`.
- **`BY ONLY`.** It drops the conditional and `H`. The certificates are not bound to either
  leaf (`only_justification_unbound`, `only_qed_unbound`).
- **Wrong premise.** Citing `Gap!Upper` instead of `Gap!Lower` changes the justification
  (`wrong_unbound`).
- **Swapped and changed goals.** These change both obligations:
  - `ASSUME flag PROVE x < y` (`swapped_*_unbound`, compared by encoded CNF);
  - `ASSUME x <= y` (`changed_*_unbound`).
- **Missing proofs.** `OMITTED`, missing and bare `OBVIOUS` give `Error.status`, on either side.
- **Leakage.**
  - `H` is not a fact of the justification or of a step inside it.
  - The conditional is not a fact of `QED`.
  - In a `SUFFICES ASSUME` nested in a step's proof, `H` is a fact of the nested `QED` only.
    Plain `BY` at the enclosing `QED` is refused.
- **Binding.**
  - A `NEW` assumption gives `unsupportedSuffices`. The unnamed step with several ordinary
    assumptions is read with [component facts](#sequent-components), one key each. A
    named step is read [separately](#named-sequent-suffices), with one or
    [several](#sequent-assumptions) assumptions; `LeafPolicy.sequent` reads neither of its plain
    leaves.
  - A label gives `unsupportedLabel`.
  - `DEF` gives `definitionNotInScope`.
  - `[](…)` gives `actionOrTemporal`.
  - A `USE`d fact under plain `BY` gives `Error.selection`.
  - `x * y < 3` gives `Error.premise`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits
```

**Named `CASE P`.** The integer client reads a named proof step `<n>l. CASE P` (TLA+2 §7.4.2).
This is the proof step, not the expression `CASE p -> e [] …`, which the typed fragment does
not lower.

- **Reference audit.**
  - tlapm reads `CASE P` as the assertion `ASSUME P PROVE G` for the current goal `G`
    ([`Proof.Simplify`, `Pcase`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L424-L430)). Exhaustiveness is not
    checked at the steps.
  - For a named step, `prove_assertion` hides `P` in the step's proof and binds the step's
    name to it, so `P` is usable only by citing the step. `use_assertion` adds the judgment
    `ASSUME P PROVE G` after the step, again hidden behind the name
    ([`p_gen.ml`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L211),
    [`Assert`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L340-L349)). `P` is not a fact after the step.
  - The `QED` obligation has the judgments as facts, and the back end proves `G` from them.
    That is where the cases are shown to be exhaustive. The SMT back end prints a judgment
    with one visible assumption as `(=> P G)`
    ([`smtlib.ml`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/backend/smtlib.ml#L268-L279)).
  - The shared front end already scoped named `CASE` for the exact checker (`resolveProof`:
    `FactRef.caseCondition` inside the step's proof, `FactRef.branch` after it). It is
    unchanged, and so is its own syntactic complement check (`Complementary`).
    `prepareProofWith` now scopes the step the same way (`ProfiledProof.caseOf`) and returns
    `P` lowered. An unnamed `CASE` is still refused by the projection (`unsupportedCase`).
- **`LeafScope`.** `Origin.condition n l` and `Origin.branch n l` have `Retention.citation`.
  Only `Citation.condition n l` and `Citation.branch n l` name them (`names_condition`,
  `names_branch`), so `ONLY` keeps them only when cited and plain `BY` adds neither
  (`mem_usableFacts_plain` is unchanged).
- **Cut.** `Steps.Tree.caseOf` checks the step's proof over the context and `P`
  (`supposing`), and the later leaves over the context and the branch `P => G` (`branching`).
  The kernel builds the branch itself (`Steps.conditional`), from `P` and the current goal,
  and only where `P` is decided (`Steps.decides`). `Steps.Statement.valid_of_caseOf` proves
  the branch in every valuation of the context from the step's proof, so the branch is
  derived in Lean, not taken from source. No branch says the cases are exhaustive: the leaf
  that cites them proves `G`, with its own evidence.
- **Disjunction elimination.** `Steps.Statement.valid_of_cases` is the same decomposition with
  an explicit closing obligation: `G` under `P`, `G` under `Q` and `P \/ Q`, each under the
  context, give `G`. Both conditions must be decided. In the tagged semantics `P \/ Q` says
  nothing about non-Boolean `P` and `Q`, so the rule does not assume exhaustiveness on
  untyped values.
- **Adapter.** `Profile.toTreeWith` now carries the current goal, builds the same scopes and
  refuses an undecided `P` (`Error.premise`). Both facts must be cited, so the default
  `BY ONLY` policy reads these proofs. Plain `BY` in a branch's proof is refused by the
  default and by `LeafPolicy.sequent`.
- **Not touched.** `ByOnly`, the direct encoder, Alethe, `SoundReduction` and the exact
  checker. The obligations of every existing example are unchanged.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/Case/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1>1. CASE x < y
  BY ONLY <1>1, Gap!Upper, Width, Small
<1>2. CASE y <= x
  BY ONLY <1>2, Gap!Lower
<1> QED BY ONLY <1>1, <1>2
```

Every leaf needs arithmetic:

- `<1>1` needs integrality, like the leaf proof (Farkas `1, 1, 1`).
- `<1>2` needs `¬(x < y) ∨ ¬(y ≤ x)` (Farkas `1, 1`).
- `QED` needs `x < y ∨ y ≤ x` (Farkas `1, 1`): the cases are exhaustive only over the integers'
  order, not as propositional atoms.

`gap` proves the theorem by the cut from the three certified leaves. `gap_by_cases` proves it
by `valid_of_cases`, from the two branch certificates and a separate certificate for
`x < y \/ y <= x` over the domains.

The controls are:

- **Uncovered cases.** `QED BY ONLY <1>1` (`uncovered_unbound`) and `CASE y < x`, which leaves
  `x = y` out (`gapped_qed_unbound`): the `QED` certificate is bound to neither, and both
  `QED`s are invalid.
- **Incomplete branches.** `OMITTED`, missing and `OBVIOUS` give `Error.status`, in a branch
  proof or at `QED`.
- **Changed guard and conclusion.**
  - `CASE x <= y` changes `<1>1` and `QED` (`guard_*_unbound`).
  - Cases inside the proof of a step `flag \/ x = y` prove that formula. Their branches are
    `P => (flag \/ x = y)` (`conclusion_branches`), and neither certificate binds
    (`conclusion_*_unbound`).
- **Leakage.**
  - `P` is a fact only of its own branch's proof and of steps inside it.
  - After the step, `<1>1` names the branch, also inside `<1>2`'s proof.
  - Neither `P` nor the branch is a fact of `QED` or of an enclosing block.
  - A branch proof that does not cite its step has no `P` (`dropped_unbound`).
  - Plain `BY` in a branch proof is refused.
- **Binding.**
  - An unnamed `CASE` gives `unsupportedCase`.
  - `<1>2` cited in `<1>1`'s proof gives `stepNotInScope`.
  - `DEF` gives `definitionNotInScope`.
  - `CASE x * y < 3` gives `Error.premise`.
- **Defaults.** `LeafPolicy.sequent` gives the default's obligations on this proof. The
  `PICK` control that replaced the old `CASE` control in `Integer.Suffices.Examples` is still
  `unsupportedStep`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Case.Audits
```

**Unnamed `HAVE F`.** The integer client reads an unnamed proof step `<n> HAVE F` on a current
goal written `H => G`, with `H` decided.

- **Reference audit.**
  - TLA+2 §7.5.4
    ([guide, p. 27](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=30); the
    fetched PDF's SHA-256 is
    `ace1b572ff0c80965de6db654dae69847ec63debe11c595c428d7367ea194951`): `HAVE F` is correct
    only when the current goal is syntactically `H => G`. The step is then equivalent to
    `SUFFICES ASSUME F PROVE G` with a `BY ONLY` proof that may use only the fact
    `ASSUME F PROVE G`. The guide also says that `H => F` must be an obvious consequence of
    the known facts; the `BY ONLY` sentence, and tlapm, are stricter.
  - tlapm turns the step into exactly that `SUFFICES`, numbered as the `HAVE` step, with the
    proof `BY ONLY` the step's own fact, and reports an error for a goal that is not an
    implication after unfolding definitions
    ([`Proof.Simplify`, `Have`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L192-L222)).
    Its obligation is therefore `(F => G) => (H => G)`, with the declaration domains and no
    other fact (`Forget` hides facts, not domains). The parser takes no proof after `HAVE`
    ([`p_parser.ml`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_parser.ml#L357-L358)).
  - After the step, `Proof.Gen.prove_assertion ~suffices:true` adds `F` to the context
    ([`p_gen.ml`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L184)),
    visible when the step is unnamed and hidden when it is named. So, after an unnamed
    `HAVE`, plain `BY` uses `F` and `ONLY` drops it, and no name cites it. After a named
    `<n>l. HAVE F`, only a citation of `<n>l` (or `USE <n>l`) makes `F` usable: TLA+2 §7.6.2
    says that after a `SUFFICES` step its name denotes the step's assumptions. `H` is not a
    fact after either form, and the facts end with the block, as for every step.
  - The shared front end already reads the unnamed form for the exact checker (`resolveProof`,
    [HAVE steps](tla-proof-front-end.md#have-steps)): the implicit proof is a generated
    `BY ONLY` leaf citing the antecedent (`FactRef.antecedent`), which proves `F` from `H` and
    the domains, and the rest of the block has `F` as a fact (`FactRef.had`). A named `HAVE`
    and a goal not written `H => G` give `unsupportedHave`. `prepareProofWith` now resolves
    the unnamed form the same way (`ProfiledProof.have`), with `H`, `F` and `G` lowered and
    the generated leaf.
- **Admitted form.** The client reads that front-end form and nothing else. Its implicit
  proof, `F` from `H`, is stronger than tlapm's obligation: `F` from `H` gives
  `(F => G) => (H => G)`. A certificate for it therefore proves the reference obligation too,
  but a `HAVE` whose `F` does not follow from `H` (while `G` does) is refused by the evidence,
  not accepted. The named form has its own, exact reading
  ([below](#named-have)); the unnamed reading is unchanged.
- **`LeafScope`.** `Origin.antecedent` has `Retention.citation`, and only the generated
  `Citation.antecedent` names it (`names_antecedent`); `Citation.ofName` never returns that
  citation. `Origin.had` has `Retention.context`, and no citation names it (`not_names_had`).
  `mem_usableFacts_plain` now also lists `.had`. `LeafPolicy.had` reads plain `BY` in a scope
  with `.had` (`reads_had`); the default and `LeafPolicy.sequent` do not.
- **Cut.** `Steps.Tree.have F justification rest`. `Steps.implication` reads `H` and `G` from
  the current goal itself, and only where it is `H => G` with `H` decided
  (`Steps.decides`). The implicit proof's leaves are checked over the context and `H`
  (`justifying`, goal `F`), the rest of the block over the context and `F` (`having`, goal
  `G`). `Steps.Statement.valid_of_have` proves `H => G` from both, in every valuation of the
  context: if `H` holds, the implicit proof gives `F` and the rest gives `G`; otherwise the
  implication holds because `H` is a Boolean. `Tree.valid_of_leaves` and
  `Tree.valid_of_scoped` cover the new node with unchanged statements.
- **Adapter.** `Profile.toTreeWith` refuses a goal that `Steps.implication` does not read
  (`Error.premise`), checks the generated leaf with `checkLeafWith` like any other leaf
  (`FactRef.antecedent` maps to `Citation.antecedent`), and builds the same scopes.
- **Not touched.** `ByOnly`, the direct encoder, Alethe, `SoundReduction`, the exact checker
  and its `HAVE` reading. The obligations of every existing example are unchanged.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/Have/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1>1. x < y => flag
  <2> HAVE x + 1 <= y
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

- The implicit proof's usable facts are the three domains and `x < y`. Its lemma
  `x < y ⇒ x + 1 ≤ y` needs integrality (`justification_valid`).
- `<2> QED` needs `F`: without it, `x = y = 0, d = 1` is a countermodel. With it,
  `x + 1 <= y < x + d <= x + 1` is impossible (Farkas `1, 1, 1`; `continuation_valid`).
- `<1> QED` needs `<1>1` (`qed_valid`). `implication_valid` derives `x < y => flag` under the
  theorem's context by the cut, and `gap` proves the theorem from evidence for the three
  leaves (`Steps.Proof.valid_of_scopedEvidence`).

The controls are:

- **Policies.** The default and `LeafPolicy.sequent` refuse the plain `<2> QED`.
- **`ONLY`.** `<2> QED BY ONLY Gap!Upper, Width, Small` drops `F`. The default reads it, and
  the certificate is not bound to it (`only_unbound`). On that proof `LeafPolicy.had` gives the
  default's obligations.
- **Changed `F`.** `HAVE x + 2 <= y` changes both parts. Neither certificate is bound
  (`changed_justification_unbound`, `changed_continuation_unbound`), and the implicit proof is
  invalid (`x = 0, y = 1`).
- **Missing evidence.** `OMITTED`, missing and `OBVIOUS` continuations give `Error.status`.
  The implicit proof is a leaf of the proof, so the cut needs its evidence too.
- **Visibility.** `H` is a fact of the implicit proof only, and `F` of the rest of the block
  only. The hypotheses, assumptions and `USE`d facts are not facts of the implicit proof.
  `<2> USE Spare` before the step gives `Error.selection` under the plain continuation.
  `HIDE Spare` after it gives back the same obligations. Under `BY ONLY`, the `USE`d fact is
  dropped and the default reads the proof.
- **Nested leakage.** `F` is not a fact of `<1> QED`, and plain `BY` there is refused. A step
  after the `HAVE` sees `F`, and its leaf has the continuation's obligation. The `QED` that
  cites that step under `ONLY` does not see `F`.
- **Binding.** A `HAVE` on the goal `flag` gives `unsupportedHave`, and `x * y < 3 => flag`
  gives `Error.premise`. The same proof with `<2>1. HAVE` resolves to
  `ProfiledProof.namedHave`, whose continuation does not see `F` without the name.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Have.Audits
```

<a id="named-have"></a>
**Named `<n>l. HAVE F`.** The integer client reads a named `HAVE F` on a current goal written
`H => G`, with `F` decided, by the reference's exact obligations rather than the unnamed
step's stronger cut.

- **Reference audit** (same pins as above).
  - tlapm's `Have` rewrite keeps the step number (`renumber_step (step_number stepno)`), so
    `<n>l. HAVE F` becomes the named `<n>l. SUFFICES ASSUME F PROVE G` with the proof
    `BY ONLY` the step's own sequent (`By ({facts = [Ix 2]}, true)`). Its obligation is
    `(F => G) => (H => G)`, with the declaration domains and no other fact.
  - TLA+2 §7.6.2 ([guide, p. 32](https://lamport.azurewebsites.net/tla/tla2-guide.pdf#page=35)):
    for `σ SUFFICES A`, inside the step's proof `σ` denotes `A`, and outside it denotes the
    assumptions of `A`. So in the implicit proof `<n>l` is the sequent `ASSUME F PROVE G`, and
    in the rest of the block it is `F`. `prove_assertion ~suffices:true` makes `F` hidden for a
    named step, so only `<n>l` (or `USE <n>l`) makes it usable. `H` is a fact nowhere.
- **Front end.** Only `prepareProofWith` projects the named step (`project … namedHave`), as
  `ProofPlan.namedHave`. `resolveProfiled` generates the implicit proof `BY ONLY <n>l`, where
  `FactRef.step <n>l` is the sequent, with the domains in scope. In the rest of the block
  `<n>l` is visible as an ordinary step name whose formula is `F`, so citations, `USE`,
  `HIDE`, nested proofs and block scoping are those of a labelled step. `prepare` and
  `prepareLeafWith` refuse a named `HAVE` exactly as before.
- **Cut.** `Steps.Tree.namedHave level label F justification rest`. `Steps.consequent` reads
  `G` from the current goal. `Steps.sequencing` is the current goal `H => G` with the sequent
  `F => G` (built by `Steps.conditional`, only where `F` is decided) as an `Origin.step` fact;
  `Steps.naming` is `G` with `F` as an `Origin.step` fact. These are the two parts of
  `SUFFICES ASSUME F PROVE G` up to the facts' origins (`sequencing_obligation`,
  `naming_obligation`), so `Statement.valid_of_namedHave` is
  `Statement.valid_of_sufficesSequent` on them. `H` need not be decided.
- **Adapter.** `Profile.toTreeWith` refuses a goal that `Steps.consequent` does not read or an
  undecided `F` (`Error.premise`), and checks the generated leaf like any other leaf. No new
  `Origin`, `Citation`, `FactRef` or `LeafPolicy`; unnamed `HAVE` and every other example keep
  their obligations.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/NamedHave/Examples.lean) proves
`ScopedGap.Gap` under the default policy with:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y
  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The implicit proof's facts are the three domains and `x + 1 <= y => flag`, and its goal is
`x < y => flag`; integrality refutes `x < y`, `~flag`, `~(x + 1 <= y)` (`justification_valid`).
The two later leaves have the unnamed proof's obligations, so its refutations are reused
(`continuation_obligation`, `qed_obligation`). `implication_valid` and `gap` follow by the cut.

**Discriminating proof.** With `<2>h. HAVE x + 1 <= y /\ ~flag`, the exact obligation holds
and uses the sequent: from `x < y` and `~flag`, it gives `~(x + 1 <= y)`, which integrality
refutes (`exact_gap`). The unnamed step's stronger cut would have to prove `F` from `x < y`
alone, which `x = 0, y = 1, flag = TRUE` refutes; `stronger_justification` shows that
obligation and `stronger_unbound` that the exact certificate is not bound to it. The
countermodel is checked in Lean on the same leaf obligation by
[`ExactHave.Examples.stronger_invalid`](#exact-unnamed-have).

Controls:

- **Labels.** A consistent rename gives the same obligations. The old label, the label before
  the step and a reused label are refused (`stepNotInScope`, `duplicateStepLabel`).
- **Wrong citation and `ONLY`.** Without `<2>h`, `ONLY` drops `F` (`only_unbound`); citing
  `Gap!Lower` instead changes the obligation (`wrong_unbound`).
- **`H` and plain `BY`.** `H` is a fact of no leaf. A plain `<2> QED`, with or without `<2>h`,
  is read by none of the policies `byOnly`, `sufficient`, `sequent` and `had`; the opt-in
  `LeafPolicy.namedHad` reads it ([below](#named-have-plain)).
- **`USE` and `HIDE`.** `USE <2>h` under `ONLY` is dropped; `USE` then `HIDE <2>h` gives back
  the same obligations; under those policies plain `BY` after `USE <2>h` is refused (the
  reference would use `F`; the client refuses rather than weakens).
- **Nested leakage.** `<1> QED` cannot cite `<2>h`. A later step's nested proof cites it, and
  the `QED` that cites only that step has `F` in scope but not usable.
- **Changed goals.** `HAVE` on the goal `flag` gives `unsupportedHave`; `<1>1. x <= y => flag`
  and `HAVE x + 2 <= y` unbind the certificates; `HAVE x * y < 3` gives `Error.premise`; an
  undecided `H` is read, but the implicit proof then has no typed encoding.
- **Rejected evidence.** The unnamed proof's implicit-proof certificate is not bound here
  (`unnamed_certificate_unbound`), a refutation without the integer lemma is rejected, and
  `OMITTED`, missing and `OBVIOUS` continuations give `Error.status`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.NamedHave.Audits
```

<a id="exact-unnamed-have"></a>
**Unnamed `HAVE F`, exact reading (opt-in).** `Profile.toProofWith policy resolved
(exactHave := true)` reads an unnamed `HAVE F` on a current goal written `H => G`, with `F`
decided, by the same pinned tlapm obligation as the named form, `(F => G) => (H => G)`. Without
the flag (the default, and `toProof`) the stronger cut above is unchanged, so its certificates
and APIs stay as they were.

- **Reference audit** (same pins). For an unnamed step, tlapm's `Have` rewrite gives an
  unnamed `SUFFICES ASSUME F PROVE G` whose proof is `BY ONLY` the step's own sequent (the
  generated step number has no source name). After it, `prove_assertion ~suffices:true` makes
  `F` visible because the step is unnamed: plain `BY` uses it, `ONLY` drops it. `H` is a fact
  nowhere.
- **Front end.** Unchanged. `resolveProfiled` already generates the implicit proof as
  `BY ONLY FactRef.antecedent unit`, which source cannot write, with the domains in scope, and
  gives the rest of the block `F` as `FactRef.had`. The resolution does not depend on the
  reading.
- **Adapter.** `Profile.toTreeAs true` binds the generated fact (`Origin.antecedent`, named
  only by `Citation.antecedent`, which `Citation.ofName` never returns:
  `LeafScope.ofName_ne_antecedent`) to the sequent `F => G`, built by `Steps.conditional` where
  `F` is decided, and the implicit leaf proves the current goal `H => G`. The rest of the block
  is the stronger reading's: `F` is an `Origin.had` fact, read under plain `BY` by
  `LeafPolicy.had` and dropped by `ONLY`. A goal that `Steps.consequent` does not read or an
  undecided `F` gives `Error.premise`; `H` need not be decided. No new `Origin`, `Citation`,
  `FactRef` or `LeafPolicy`, and no policy reads more leaves than before.
- **Cut.** `Steps.Tree.exactHave F justification rest`, with `Steps.exactJustifying` and
  `Steps.exactHaving`. The named and the exact unnamed readings are instances of one
  origin-parametrised cut: `Steps.haveSequent origin` and `Steps.haveContinuation origin`
  have the obligations of `SUFFICES ASSUME F PROVE G` whatever the origin
  (`haveSequent_obligation`, `haveContinuation_obligation`), so
  `Statement.valid_of_haveCut` is `valid_of_sufficesSequent` on them, and
  `valid_of_namedHave` and `valid_of_exactHave` are its instances.
- **Countervaluations.** `Integer.not_valid_of_model` is the converse direction of
  `valid_of_unsat` for one model: a typed valuation whose model satisfies the encoded problem
  refutes the source obligation. `Integer.not_valid_of_assignment` (and
  `Leaf.Scoped.not_valid_of_assignment`) take the valuation from an integer and Boolean
  assignment, whose UFLIA model (`assignmentModel`) the kernel evaluates.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/ExactHave/Examples.lean) proves
`ScopedGap.Gap` under `LeafPolicy.had`, read exactly, with:

```
<1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The implicit proof's facts are the three domains and the sequent `F => flag`; its goal is
`x < y => flag`. Both parts have exactly the obligations of the named discriminating proof
(`justification_obligation`, `continuation_obligation`), so its refutations are reused; the
refutation must use the sequent. `implication_valid` and `gap` follow by the cut.

**Exact only.** Without the flag, the same resolution is read by the stronger cut, whose
implicit proof must prove `x + 1 <= y /\ ~flag` from `x < y` and the domains
(`stronger_justification`). The assignment `x = 0, y = 1, flag = TRUE` satisfies that leaf's
encoded hypotheses and negated goal in the kernel, so the leaf is invalid in every policy
(`stronger_invalid`), and the exact certificate is not bound to it (`stronger_unbound`). A
control assignment `x = y = 1` falsifies `x < y`, so the check is not vacuous.

Controls:

- **Default stability.** `toProofWith .had resolved` (flag off) gives `Steps.Tree.have`, and
  every existing example, including `Have.Examples` and `NamedHave.Examples`, builds with its
  obligations unchanged. The exact reading of `Have.Examples`' own proof has the named proof's
  implicit obligation.
- **`ONLY` and plain `BY`.** `<2> QED BY ONLY Gap!Upper, Width, Small` drops `F`
  (`only_unbound`). The default policy and `LeafPolicy.sequent` still refuse the plain
  continuation, read exactly or not.
- **Scope.** Beyond the theorem's context, the leaves' scopes have only the generated sequent
  (implicit proof), `F` (rest of the block) and `<1>1` (`<1> QED`): `H` is a fact of no leaf,
  and the generated fact reaches no other leaf, including a later step's nested proof, which
  sees `F` and has the continuation's obligation.
- **Changed goals and formulas.** `<1>1. x <= y => flag` and `HAVE x + 2 <= y /\ ~flag`
  unbind the certificates; `HAVE x * y < 3` gives `Error.premise`. An undecided `H` is read
  exactly (with no typed encoding for the implicit proof), while the stronger reading refuses
  it (`Error.premise`).
- **Missing evidence.** `OMITTED`, missing and `OBVIOUS` continuations give `Error.status`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.ExactHave.Audits
```

<a id="named-have-plain"></a>
**Plain `BY` in a named `HAVE` continuation (opt-in).** `LeafScope.LeafPolicy.namedHad` reads
plain `BY` in the rest of the block of a named `<n>l. HAVE F`, and in the blocks nested in it,
where the reference uses `F` exactly when `<n>l` is cited or actively `USE`d.

- **Reference audit** (same pins). `prove_assertion ~suffices:true` adds `F` as a `Hidden`
  fact after a named step. [`Proof.Simplify`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L67-L94)
  turns `BY f₁, …, fₙ` into `USE f₁ … USE fₙ`, followed by `Forget n` under `ONLY`, and a
  `USE` step, with `ONLY` or not, into the same steps
  ([`Use`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_simplify.ml#L171-L181)). In [`Proof.Gen.gen_step`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L287-L333)
  `USE f` adds `f` as a `Visible` fact, `HIDE f` hides matching facts and `Forget n` hides every
  visible fact but the last `n`. So: an explicit citation uses `F`; an active `USE <n>l` makes
  plain `BY` use it; `HIDE <n>l` revokes that `USE`, though a later citation still uses `F`;
  `ONLY` (in `BY ONLY` or `USE ONLY`) ignores every uncited `USE`d fact. A `USE` inside a step's
  proof does not reach the rest of the block, and nothing reaches the enclosing block.
- **Front end.** Unchanged. `Scope.apply` already applies `USE`, `HIDE` and `USE ONLY`, so a
  `USE`d `<n>l` is among a leaf's usable facts without being cited.
- **Origin and policy.** `Origin.namedHad level label` is the formula of a named `HAVE` step in
  its continuation. It has citation retention and is named only by
  `Citation.namedHad level label` (`names_namedHad`). Unlike `Origin.step` it is not shared with
  every labelled assertion, so `LeafPolicy.namedHad` reads plain `BY` only in a scope that has
  such a fact (`reads_namedHad`) and not after every step. The adapter tags `F` this way only
  under a policy that names the origin (`Steps.Tree.namedHad`, `Steps.namedHaving`); every
  other policy keeps `Origin.step` and `Steps.Tree.namedHave`. The obligations are the same
  (`namedHaving_obligation`), and so is the cut (`Statement.valid_of_namedHad`, an instance of
  `valid_of_haveCut`).
- **Typed `USE` retention.** `LeafPolicy.retained` stands a citation for a `USE`d fact only if
  it is a `.namedHad` fact the policy reads plain `BY` at (`retained_eq_some`), and
  `LeafPolicy.useCitations` gives none under `ONLY` (`useCitations_only`) or under the four
  earlier policies (`useCitations_eq_nil`, `useCitations_earlier`). `checkLeafWith` appends these
  citations to the leaf's own at a plain leaf, then compares the front end's selection with
  `usableFacts` as for every leaf. `mem_usableFacts_using` proves what such a selection can
  contain: a domain, a `SUFFICES` assertion or assumption, an unnamed `HAVE` formula, a fact a
  source citation names, or a named `HAVE` formula that a reported `USE`d fact has as origin
  and that the policy names. Any other `USE`d fact (an assumption, a hypothesis, another step)
  is still refused (`Error.selection`), not admitted.

[The examples](../../../Silmaril/ProofFormats/TLA/Integer/NamedHave/Plain/Examples.lean) read the
discriminating proof (`F = x + 1 <= y /\ ~flag`) with a plain continuation:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2> QED BY <2>h, Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

- **Cited and used.** `BY <2>h, …` (`cited_gap`) and `<2> USE <2>h` then `BY …` (`used_gap`)
  have exactly the obligations of `NamedHave.Examples.exact`, whose evidence is transferred, so
  both dependent proofs are certified. `USE Spare` then `USE ONLY <2>h` gives them too.
- **Absent.** Plain `BY Gap!Upper, Width, Small` is read without `F`, and the assignment
  `d = 1, x = y = 0, flag = FALSE` refutes it in Lean (`absent_invalid`, with a non-vacuous
  control); the cited certificate is not bound to it (`absent_unbound`).
- **Hidden and `ONLY`.** `USE <2>h`, `HIDE <2>h`, then plain `BY`, has the absent obligations;
  citing `<2>h` after the `HIDE` gives the cited ones. `USE <2>h` then `BY ONLY …` drops `F`.
- **Other active facts.** A `USE`d module assumption or ordinary step under plain `BY` gives
  `Error.selection`.
- **Nested leakage.** A `USE <2>h` inside a later step's proof reaches that proof's plain leaf
  (with the cited continuation's obligation) but not the plain `QED` after the step, which has
  `F` in scope but not usable. A plain `<1> QED` has no `.namedHad` fact in scope and is refused.
- **Unchanged.** The four earlier policies refuse the plain continuations as before and read
  `NamedHave.Examples`' proof as `Steps.Tree.namedHave` with the same obligations; every
  existing example builds unchanged. `LeafPolicy.namedHad` does not read the unnamed `HAVE`
  proof's plain continuation.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.NamedHave.Audits
```

**Unnamed and named `HAVE` cuts in one proof (opt-in).** No earlier policy reads both plain
continuations. `LeafPolicy.had` reads plain `BY` only where an unnamed `HAVE` formula is in
scope, keeps a named step's formula as `Origin.step` and retains no `USE`d fact.
`LeafPolicy.namedHad` reads plain `BY` only where a named `HAVE` formula is in scope.
`LeafScope.LeafPolicy.or p q` composes two policies. It reads exactly the leaves that `p` or
`q` reads (`reads_or`) and retains exactly the `USE`d facts that one of them retains
(`retained_or`). So `LeafPolicy.had.or .namedHad` reads plain `BY` only in a scope with an
unnamed or a named `HAVE` formula (`reads_had_or_namedHad`). Each formula keeps its own rule:
the unnamed one is visible and dropped by `ONLY`; the named one is used only when cited or
actively `USE`d. No existing policy, tree, adapter rule or obligation changes. The composed
policy is used with `Profile.toProofWith … (exactHave := true)`.

[The examples](../../../Silmaril/ProofFormats/TLA/Integer/MixedHave/Examples.lean) use
consecutive and nested cuts:

```
<1>1. x < y => flag                         <1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag                <2>h. HAVE x + 1 <= y /\ ~flag
  <2> QED BY Gap!Upper, Width, Small          <2>1. x < y => flag
<1>2. x < y => flag                             <3> HAVE x + 1 <= y /\ ~flag
  <2>h. HAVE x + 1 <= y /\ ~flag                <3> QED BY Gap!Upper, Width, Small
  <2> USE <2>h                                <2> USE <2>h
  <2> QED BY Gap!Upper, Width, Small          <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower             <1> QED BY ONLY <1>1, Gap!Lower
```

- **Certified.** Each proof has five leaves. Their obligations are those of
  `ExactHave.Examples` (implicit proofs, continuations, `QED`), so that evidence is transferred
  (`consecutive_gap`, `nested_gap`). `<1>2` and `<2>1` are checked, but nothing cites them.
- **One fact per leaf.** In each proof, one plain leaf selects the unnamed formula
  (`Origin.had`) and the other the named one (`Origin.namedHad 2 "h"`). Each selection is the
  refuted `absent` selection of `NamedHave.Plain.Examples` plus that one fact
  (`consecutive_usable`, `consecutive_dependence`). The named formula is in scope but not
  usable at the nested unnamed leaf; the unnamed formula is never in the named block's scope.
- **Without the fact.** These have the `absent` obligation, which `d = 1, x = y = 0,
  flag = FALSE` refutes in Lean (`invalid_of_absent`):
  - `BY ONLY` in the unnamed block (`onlyUnnamed_invalid`);
  - no `USE <2>h` (`unused_invalid`);
  - `USE` then `HIDE` (`hidden_invalid`);
  - `USE` then `BY ONLY` (`usedOnly_invalid`);
  - an uncited labelled step in the named block (`labelled_invalid`).

  Citing `<2>h` after the `HIDE` gives the certified obligations back.
- **Refused, not weakened.**
  - A `USE`d ordinary step, earlier step or module assumption gives `Error.selection`.
  - A labelled step in place of the unnamed `HAVE`, and a plain `<1> QED`, have no `HAVE`
    formula in scope and give `Error.status`.
  - Each of the five earlier policies refuses the consecutive proof.
  - Without `exactHave`, the unnamed implicit proof is `ExactHave.Examples`' refuted stronger
    leaf.
- **Nesting.** `LeafPolicy.namedHad` alone already reads the nested proof, with the same
  obligations, because the unnamed cut's plain leaf is in the named formula's scope.
  `LeafPolicy.had` refuses it. A `USE <2>h` before `<2>1` reaches the nested leaf, as in
  tlapm, which then selects both formulas.

**Reference comparison.** `tests/semantics/tla-have-scope/check.py` runs the pinned tlapm
(`290e5f01`, an accepted archive of [the pinned tools](tla-instance-theorems.md#pinned-tools))
with `-N --printallobs` on a mirror of each of 13 sources. It compares the visible facts of every
leaf's obligation with the client's selection. It also runs the backends: they prove both
mixed proofs and do not prove the leaf without `USE`.

tlapm rejects citations of theorem hypotheses and makes all of them visible. So the mirror
drops the hypotheses no leaf cites and keeps `Upper` unlabelled; a leaf that cites
`Gap!Upper` sees it in tlapm, except under `ONLY`.

tlapm agrees on each point:
- the unnamed formula is visible after its step and dropped by `ONLY`;
- `<2>h` is used only when cited or `USE`d, and `HIDE` and `ONLY` revoke the `USE`;
- neither formula leaves its block;
- uncited labelled steps and module assumptions are not used;
- a `USE` before a nested step reaches its proof.

Where tlapm uses a `USE`d ordinary step or assumption, the client refuses the leaf.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.ExactHave.Audits
python3 -I tests/semantics/tla-have-scope/check.py --tlapm-archive PATH
```

<a id="named-suffices"></a>
**Named `<n>l. SUFFICES F`.** The integer client reads a named `SUFFICES F` for a formula `F`.
A named `SUFFICES ASSUME H PROVE F` is read [separately](#named-sequent-suffices); `NEW` is not
read.

- **Reference audit** (pinned tlapm `290e5f01`, `-N --printallobs` and the backends; TLA+2
  §§7.4.4, 7.6.2).
  - *Justification* (the step's proof, whose goal is the current goal `G`): `F` is visible as
    for an unnamed step. Plain `BY` uses it uncited, and `ONLY` drops it. There `<n>l` denotes
    `F` itself, not the reduction sequent: `BY ONLY <n>l` proves `F`. A proof nested in the
    justification sees `F` and can cite `<n>l`. `USE <n>l` adds a copy of the same fact, which
    `ONLY` drops.
  - *Continuation* (the rest of the block, whose goal is `F`): `<n>l` denotes the assumptions
    of `F`, of which there are none. tlapm expands it to `TRUE`, so `QED BY ONLY <n>l` does not
    prove `F`. `F` is not a fact there.
  - *Later scope*: outside the block, tlapm rejects `<n>l` (`Operator "<n>l" not found`).
  - `HIDE <n>l` hides `F` after a `USE <n>l`; without one, tlapm rejects it.
- **Supported subset.** The step's name denotes `F` in the justification and in proofs nested
  in it, where `F` is already usable. The `TRUE` reading after the step is not modelled: the
  name is not in scope there.
- **Front end.** Only `prepareProofWith` projects the step
  (`ProfiledProof.namedSufficesFormula`); `prepare` and `prepareLeafWith` still refuse it. The
  justification is resolved exactly as the unnamed step's, with `F` as
  `FactRef.sufficient`. The step's name cites that same fact there, through the mechanism that
  makes a named `CASE` cite its condition (`Names.cases`). The rest of the block continues from
  the scope before the step, without the name. So citing, `USE`ing or `HIDE`ing `<n>l` in the
  continuation or a later block is `stepNotInScope`.
- **LeafScope.**
  - `Origin.namedSufficient n l` has context retention, like `Origin.sufficient`: it is
    usable unless `ONLY`.
  - Only `Citation.namedSufficient n l` names it (`names_namedSufficient`), so `ONLY` keeps it
    when cited. `not_names_sufficient` still holds for the unnamed form.
  - `LeafPolicy.namedSufficient` reads plain `BY` only in a scope with such a fact
    (`reads_namedSufficient`). It retains no `USE`d fact (`LeafPolicy.retained` is unchanged).
  - `mem_usableFacts_plain` and `mem_usableFacts_using` add the named assertion to the
    context-made-usable facts. That is the only fact they add.
- **Cut.** `Steps.Tree.namedSuffices` is the unnamed `SUFFICES F` cut with `F` tagged
  `Origin.namedSufficient n l` in the justification (`Steps.namedAssuming`). The obligations
  are the same (`namedAssuming_obligation`), and `Statement.valid_of_namedSuffices` is
  `valid_of_suffices`. `F` is never assumed: the rest of the block must prove it.
- **Adapter.** `citationIn` reads a cited `FactRef.sufficient` only where the scope's fact has
  origin `namedSufficient`, so the unnamed form's assertion stays uncitable. `BY ONLY` leaves
  are read under every policy. Plain `BY` in the justification needs
  `LeafPolicy.namedSufficient`; compose it with `LeafPolicy.sufficient` to read both forms.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/NamedSuffices/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1>s. SUFFICES x + 1 <= y \/ flag
  BY ONLY <1>s, Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

- **Certified.**
  - The cited proof (`cited_gap`, default policy) and its plain variant
    `BY Gap!Upper, Width, Small` (`plain_gap`, under `LeafPolicy.namedSufficient`) have
    exactly the obligations of [the plain-`BY` example](#plain-suffices)
    (`cited_obligations`, `plain_obligations`), whose evidence is transferred.
  - The justification cites `Citation.namedSufficient 1 "s"`, and its last usable fact is `F`
    with that origin (`cited_usable`).
  - A step nested in the justification that cites `<1>s` has the same obligation.
- **Without the fact.** These leaves have the `absent` obligation, which `d = 1, x = y = 0,
  flag = FALSE` refutes in Lean:
  - `BY ONLY Gap!Upper, Width, Small` (`only_invalid`);
  - `USE <1>s` followed by that `BY ONLY` (`usedOnly_invalid`).

  `USE <1>s` followed by plain `BY` gives the plain obligations.
- **Refused, not weakened.**
  - `stepNotInScope`:
    - `<1>s` cited or `USE`d in the continuation;
    - `<1>s` cited by a later step;
    - `<2>s` cited after its block.
  - `Error.status`: a plain `<1> QED`, which has no `SUFFICES` assertion in scope.
  - `Error.status`: the plain justification under `byOnly` and under `sufficient`.
  - `Error.selection`: `HIDE <1>s` in the justification, with or without a `USE`. The front end
    drops `F`, but the plain selection keeps it.
  - `unsupportedSuffices`: a named `SUFFICES ASSUME NEW … PROVE`.
  - `duplicateStepLabel`: a reused label.
- **Reference comparison.** `tests/semantics/tla-suffices-scope/check.py` runs the pinned
  tlapm on mirrors of 16 sources.
  - **Mirror.** The theorem's hypotheses become named module assumptions over constants. As
    in the client, they are then used only when cited, so tlapm's visible facts are exactly
    the client's. `Types` stands for the declaration domains.
  - **Visible facts.** It compares them for the cited, plain, `USE`d, nested, `ONLY`,
    `USE`+`ONLY`, `USE`+`HIDE`, plain-`QED` and continuation-citation sources.
  - **Backends.** They prove the cited and plain proofs, and do not prove the `ONLY` leaf.
    They expand `<1>s` to `F` in the justification (where `BY ONLY <1>s` proves `F`) and to
    `TRUE` in the continuation (where `BY ONLY <1>s` does not).
  - **Rejected sources.** tlapm rejects the later citation of `<2>s` and the `HIDE` without
    `USE`.

  All 16 agree. Changing one expected set, or the expected expansion, makes the script fail.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Audits
python3 -I tests/semantics/tla-suffices-scope/check.py --tlapm-archive PATH
```

<a id="named-sequent-suffices"></a>
**Named `<n>l. SUFFICES ASSUME H PROVE F`.** The integer client reads a named
`SUFFICES ASSUME H PROVE F` with one ordinary formula assumption, and, by the same list cut,
several ([below](#sequent-assumptions)). It does not read `NEW`, labelled assumptions or boxes. The label's meaning was audited on each side of the
step separately, not carried over from [named `SUFFICES F`](#named-suffices).

- **Reference audit** (pinned tlapm `290e5f01`, accepted archive `9483aa49…`,
  `-N --printallobs` and the backends, which print the label expanded; TLA+2 §§7.4.4, 7.6.2).

  | Where | What `<n>l` denotes | Is it usable uncited? |
  |---|---|---|
  | Justification (goal: the current goal) | the sequent `ASSUME H PROVE F`; `BY ONLY <n>l` proves `H => F`, not `H` | yes, as for the unnamed step; `ONLY` drops it. `H` is no fact |
  | Proof nested in the justification | the sequent | as above |
  | Continuation (goal `F`) | `H`; `BY ONLY <n>l` proves `H` | **no**, unlike the unnamed step: only a citation or `USE <n>l` (revoked by `HIDE`, ignored by `ONLY`) |
  | Block nested in the continuation | `H` | only when cited |
  | After the block | tlapm rejects it (`Operator "<2>s" not found`) | no |

  `HIDE <n>l` without an earlier `USE`, on either side, makes tlapm fail
  (`proof.Gen.set_expr`). So a plain `QED` of the named form is not proved where the unnamed
  form's is.
- **Front end.** Only `prepareProofWith` projects the step
  (`ProfiledProof.namedSufficesSequent`); `prepare` and `prepareLeafWith` still refuse it. In
  the justification the sequent is `FactRef.sufficient`, as for the unnamed step, and the
  name cites it there (`Names.cases`, as for named `SUFFICES F`). In the continuation the name
  is a visible step whose formula is `H` (`FactRef.step`), as after a named `HAVE`; `H` is not
  otherwise usable. Neither reaches the enclosing block.
- **LeafScope.** No new origin, citation or policy. The conditional reuses
  `Origin.namedSufficient n l` (context retention, cited only by `Citation.namedSufficient`),
  and `H` reuses `Origin.step n l` (citation retention, cited only by `Citation.step`). The
  existing invariants therefore cover both: `names_namedSufficient`, `names_step`,
  `mem_usableFacts_plain` and `mem_usableFacts_using` are unchanged.
- **Cut.** `Steps.Tree.namedSufficesSequent` is the unnamed `SUFFICES ASSUME` cut with those
  origins (`Steps.namedAssumingSequent`, `Steps.namedOpening`). The obligations are the same
  (`namedAssumingSequent_obligation`, `namedOpening_obligation`), and
  `Statement.valid_of_namedSufficesSequent` is `valid_of_sufficesSequent`: the conditional is
  built in Lean where `H` is decided, and discharged from the continuation's judgment.
- **Adapter.** `toTreeAs` refuses an undecided `H` (`Error.premise`). Plain `BY` in the
  justification is read under `LeafPolicy.namedSufficient`. No policy reads plain `BY` in the
  continuation because of the step (`Error.status`). Where an enclosing scope makes a policy
  read it, a `USE`d `<n>l` is not retained, so a plain leaf that sees it is refused
  (`Error.selection`), not weakened.
- **Known gap (shared with labelled steps).** tlapm rejects `HIDE <n>l` without an earlier
  `USE`; the front end treats it as a no-op, as for every step name. This is sound (no fact is
  added), but such a source is not rejected.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/NamedSequentSuffices/Examples.lean)
proves `ScopedGap.Gap` with:

```
<1>s. SUFFICES ASSUME x < y PROVE flag
  BY ONLY <1>s, Gap!Lower
<1> QED BY ONLY <1>s, Gap!Upper, Width, Small
```

- **Certified.** The cited proof (`cited_gap`, default policy) and its plain justification
  `BY Gap!Lower` (`plain_gap`, `LeafPolicy.namedSufficient`) have exactly the obligations of
  [the unnamed sequent example](#suffices-sequent), whose evidence is transferred.
  `cited_usable` and `cited_meanings` check that the justification's `<1>s` is the conditional
  and `QED`'s is `H`, and `meanings_differ` that these differ. Nested steps citing `<1>s` on
  either side have that side's obligation.
- **Without `<1>s`.** Refuted in Lean: `BY ONLY Gap!Lower` in the justification
  (`onlyJustification_invalid`, `x = 0, y = 1, flag = FALSE`); `QED BY ONLY Gap!Upper, Width,
  Small`, with or without `USE <1>s` (`onlyQed_invalid`, `usedOnly_invalid`, `d = 1,
  x = y = 0, flag = FALSE`).
- **Refused, not weakened.** A plain `QED`, cited, uncited or after `USE <1>s`, under every
  policy (`Error.status`); a `USE`d `<2>s` at a plain leaf that an enclosing `SUFFICES F`
  makes readable (`Error.selection`); `<2>s` after its block (`stepNotInScope`); `HIDE <1>s`
  in the justification (`Error.selection`); an undecided `H` (`Error.premise`); `NEW` or two
  assumptions (`unsupportedSuffices`); a labelled assumption (`unsupportedLabel`); a reused
  label (`duplicateStepLabel`).
- **Reference comparison.** `tests/semantics/tla-sequent-scope/check.py` runs the pinned tlapm
  on mirrors of 26 sources, with the mirror of `tla-suffices-scope`: 13 visible-fact
  comparisons (cited, plain, `ONLY`, `USE`d, `USE`+`HIDE` and nested on each side, and the
  unnamed control), 10 backend verdicts with the label's expansion checked (the sequent in the
  justification, `H` in the continuation, and neither where it should not be), and 3 rejected
  sources. All agree, and changing one expected set or expansion makes the script fail.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits
python3 -I tests/semantics/tla-sequent-scope/check.py --tlapm-archive PATH
```

<a id="sequent-assumptions"></a>
**`<n>l. SUFFICES ASSUME H₁, …, Hₖ PROVE F` with several assumptions.** The integer client
reads a named `SUFFICES ASSUME` with any number of ordinary formula assumptions (no `NEW`, no
label, no box), through one list cut for every arity. The unnamed step with several
assumptions, which the reference gives component facts, is read by the same cut
([below](#sequent-components)). The label's meaning was audited again with two independent
assumptions, not carried over from [one assumption](#named-sequent-suffices).

- **Reference audit** (pinned tlapm `290e5f01`, accepted archive `9483aa49…`,
  `-N --printallobs` and the backends; TLA+2 §§7.4.4, 7.6.2; tlapm
  [`Proof.Gen.prove_assertion`, `assumed_facts`](https://github.com/tlaplus/tlapm/blob/290e5f01c849f285b2ef9d6e119545dec750b76f/src/proof/p_gen.ml#L117-L184),
  [`smtlib.ml`, `Sequent`](https://github.com/tlaplus/tlapm/blob/290e5f01c849f285b2ef9d6e119545dec750b76f/src/backend/smtlib.ml#L268-L285)),
  with `x < y` and `y < x + d`:

  | Where | Named `<n>l` | Unnamed step |
  |---|---|---|
  | Justification | the sequent `ASSUME H₁, H₂ PROVE F`, visible uncited, dropped by `ONLY`; `BY ONLY <n>l` proves `H₁ => (H₂ => F)` but neither `Hᵢ`. No `Hᵢ` is a fact | the same sequent under a generated name, dropped by `ONLY` |
  | Continuation | **one combined fact**, the conjunction `/\ H₁ /\ H₂` (`assumed_facts`), usable only when cited or `USE`d (`ONLY` ignores the `USE`); `BY ONLY <n>l` proves each `Hᵢ`. No `Hᵢ` is a fact on its own | **component facts**: each `Hᵢ` its own visible fact, dropped by `ONLY` |
  | Block nested in the continuation | the conjunction, only when cited | as above |
  | After the block | `Operator "<2>s" not found` | — |

  The SMT back end prints the sequent with visible hypotheses curried, `(=> H₁ (=> H₂ F))`.
  With either assumption dropped from the step, the cited `QED` is not proved, and without
  `Gap!Lower` or without `Gap!Upper` the justification is not proved: both assumptions are used
  on both sides.
- **Cut** (`Steps`). The judgment is read over a list of assumptions. Its justification has
  the conditional `H₁ => … => Hₖ => F` (`conditionals`, curried as tlapm prints it) as a fact,
  where every `Hᵢ` is decided (`assumingSequents`); its continuation proves `F` with further
  facts `opened` (`openingWith`). `Statement.valid_of_sequentCut` proves the goal for any
  `opened` that holds wherever all the assumptions hold, discharging the conditional from the
  continuation's judgment (`holds_conditionals`). Its two instances are the reference's two
  continuations: `components` (each `Hᵢ` its own fact; `valid_of_componentsCut`) and
  `combined` (the one conjunction `conjunction [H₁, …, Hₖ]`, which holds without any `Hᵢ`
  being decided; `valid_of_combinedCut`). The one-assumption unnamed cut is the components
  instance at `[H]` (`assumingSequent_eq_assumingSequents`, `opening_eq_openingWith`), and its
  proof is now that instance rather than its own.
- **Named step.** `Tree.namedSufficesSequent` takes a list of assumptions. Its statements are
  the combined instance with the existing origins (`namedAssumingSequent`, `namedOpening`), and
  `Statement.valid_of_namedSufficesSequent` is `valid_of_combinedCut`. At `[H]`,
  `conditionals [H] F` is `H => F` and `conjunction [H]` is `H`, so the one-assumption
  obligations are unchanged (`namedAssumingSequent_obligation`, `namedOpening_obligation`, and
  the `rfl` of `NamedSequentSuffices.Examples.cited_obligations`).
- **Front end.** `prepareProofWith` projects every `Hᵢ` and `F` and lowers them separately
  (`ProfiledProof.namedSufficesSequent` with a list). For several assumptions it also projects
  the bulleted conjunction, never lowered, as the unit the name denotes after the step. The
  `FactRef`s are those of one assumption: the sequent is `FactRef.sufficient`, the name is
  `FactRef.step`. No `LeafScope` origin, citation or policy changes.
- **Adapter.** `toTreeAs` builds the conditional and the conjunction from the lowered `Hᵢ` and
  `F`, and refuses the step if any `Hᵢ` is undecided (`Error.premise`). The policies are those
  of one assumption.
- **Unnamed step.** Read with component facts, each with its own front-end key
  ([below](#sequent-components)).

[The example](../../../Silmaril/ProofFormats/TLA/Integer/SequentAssumptions/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY ONLY <1>s, Gap!Lower, Gap!Upper, Width
<1> QED BY ONLY <1>s, Width, Small
```

- **Certified** (`gap`, default policy; `plain_gap`, the plain justification under
  `LeafPolicy.namedSufficient`). Each leaf has its own certificate and LRAT refutation: the
  justification uses `¬flag`, both hypotheses and the curried conditional; `QED` uses
  `d ≤ 1`, the conjunction and the integer lemma `¬(d ≤ 1) ∨ ¬H₁ ∨ ¬H₂`.
  `justification_scope` and `continuation_scope` show that the leaves' statements are the
  kernel's, `cited_meanings` that `<1>s` is the curried conditional, then the conjunction, and
  `scopes` that each side has exactly one fact of the step.
- **Discriminating controls, refuted in Lean** (`d, x, y`; `flag = FALSE`):
  - a missing assumption: the step without `y < x + d` (`missingSecond_invalid`, `1, 0, 1`) or
    without `x < y` (`missingFirst_invalid`, `1, 0, 0`); the justification without
    `Gap!Upper` (`justificationLower_invalid`, `0, 0, 1`) or `Gap!Lower`
    (`justificationUpper_invalid`, `0, 1, 0`), which a conditional missing an assumption would
    prove;
  - an assumption leaking into the justification: a nested step proving `x < y`
    (`leakFirst_invalid`) or `y < x + d` (`leakSecond_invalid`) from `<1>s`;
  - `ONLY` dropping uncited facts: the justification without `<1>s`
    (`onlyJustification_invalid`), `QED` without it, with or without `USE <1>s`
    (`onlyQed_invalid`, `usedOnly_invalid`).
- **Refused, not weakened.** A plain `QED`, with or without `USE <1>s` (`Error.status`);
  `HIDE <1>s` in the justification (`Error.selection`); `<2>s` after its block
  (`stepNotInScope`); an undecided assumption in either position (`Error.premise`); `NEW`
  beside an ordinary assumption (`unsupportedSuffices`); a labelled assumption
  (`unsupportedLabel`).
- **Reference comparison.** `tests/semantics/tla-sequent-assumptions/check.py` runs the pinned
  tlapm on mirrors of 32 sources: 12 visible-fact comparisons (named, on each side, cited,
  plain, `ONLY`, `USE`d, `USE`+`HIDE` and nested; unnamed, plain and `ONLY`), 19 backend
  verdicts with the label's expansion checked where it is printed (the sequent in the
  justification, the conjunction in the continuation, and no other reading, component or
  assumption, as a fact), and 1 rejected source. All agree. Expecting a component fact instead
  of the conjunction makes the script fail.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits
python3 -I tests/semantics/tla-sequent-assumptions/check.py --tlapm-archive PATH
```

<a id="sequent-components"></a>
**Unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with several assumptions.** The integer client
reads the unnamed step with `k ≥ 2` ordinary formula assumptions (no `NEW`, no label, no box) by
the components instance of the [list cut](#sequent-assumptions). Each assumption is its own fact
in the rest of the block, with its own front-end key. The one-assumption unnamed step is
unchanged.

- **Reference audit** (pinned tlapm `290e5f01`, accepted archive `9483aa49…`,
  `-N --printallobs` and the backends; TLA+2 §7.4.4; tlapm
  [`Proof.Gen.prove_assertion`](https://github.com/tlaplus/tlapm/blob/290e5f01c849f285b2ef9d6e119545dec750b76f/src/proof/p_gen.ml#L117-L184)),
  with `x < y` and `y < x + d`, read again for the unnamed step rather than carried over from the
  named one:

  | Where | Unnamed step | Named `<n>l`, for contrast |
  |---|---|---|
  | Justification, and blocks nested in it | the sequent under a generated name, visible uncited, dropped by `ONLY`; neither `Hᵢ` is a fact, and neither can be proved there | the sequent, also cited by `<n>l` |
  | Continuation | **component facts**: `H₁` and `H₂`, each its own visible fact, in source order; neither the sequent nor the conjunction is a fact; `ONLY` drops both; with either dropped from the step, `QED` is not proved | **one combined fact**, `/\ H₁ /\ H₂`, only when cited or `USE`d |
  | Blocks nested in the continuation, at any depth | both components, dropped by `ONLY` | the conjunction, only when cited |
  | A sibling step after the enclosing step | neither component | — |

- **Front end.** `prepareProofWith` projects each `Hᵢ` and `F` and lowers them separately
  (`ProfiledProof.sufficesComponents`), pairing each `Hᵢ` with its key: its own projected unit
  (`FactRef.component`). In the justification the sequent is `FactRef.sufficient`, keyed by
  `F`'s unit, as for one assumption. In the rest of the block, and the blocks nested in it,
  each component is a context fact: `ONLY` drops it, `USE ONLY` drops it, and it is not in an
  enclosing or later block.
  - **Keys.** The keys of one step are distinct and distinct from every other step's, also
    for two steps with the same formulas (`twice_keys`: `14, 15` and `17, 18`). They are fixed
    by the source up to the step: editing a later leaf keeps them (`stable_keys`).
  - **No author-visible name.** No citation names a component: `Citation.ofName` cannot
    produce one, `USE` and `HIDE` cannot name one, and a component is selected only together
    with its siblings, by plain `BY`.
  - **Unchanged.** `prepare` still refuses the step (`unsupportedSuffices`; the
    `sufficesSequentRejected` guard in `ProofFrontEnd/Examples.lean`), and the exact checker
    certifies nothing from `FactRef.component`. The one-assumption step keeps
    `ProfiledProof.sufficesSequent`, `FactRef.assumed` keyed by `F`'s unit, and its
    `assumeLabel` hypothesis in the exact checker (`missingSecond_shape`).
- **Cut** (`Steps`). `Tree.sufficesComponents` has the justification
  `assumingComponents` (the conditional `H₁ => … => Hₖ => F` as one `.sufficient` fact, where
  every `Hᵢ` is decided) and the continuation `openingComponents` (each `Hᵢ` its own `.assumed`
  fact). Its rule is `Statement.valid_of_sufficesComponents`, the existing
  `valid_of_componentsCut`. With one assumption its leaves are those of `Tree.sufficesSequent`
  (`Tree.sufficesComponents_singleton`), so the list reading is conservative over the
  one-assumption contract.
- **Adapter.** `toTreeAs` builds the conditional from the lowered terms, refuses an undecided
  `Hᵢ` (`Error.premise`) or a repeated key (`Error.selection`), and tags each `Hᵢ` with
  `FactRef.component key`. The usable facts the front end reports must be exactly these, key by
  key (`checkLeafWith`): a result that omits an assumption, reports one under another key or
  reports one in the justification is refused (`Error.selection`), never reconciled. Plain `BY`
  on either side is read under `LeafPolicy.sequent`, as for one assumption.

[The example](../../../Silmaril/ProofFormats/TLA/Integer/SequentComponents/Examples.lean) proves
`ScopedGap.Gap` with:

```
<1> SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY Gap!Lower, Gap!Upper, Width
<1> QED BY Width, Small
```

- **Certified** (`gap`, under `LeafPolicy.sequent`). The justification's obligation is the named
  step's (`justification_obligation`), so the named fixture's LRAT refutation checks it. `QED`
  has two component facts instead of the conjunction (`continuation_differs`): its CNF is
  `d ≤ 1`, `H₁`, `H₂` and `¬flag`, refuted with the integer lemma `¬(d ≤ 1) ∨ ¬H₁ ∨ ¬H₂`.
  `justification_scope` and `continuation_scope` show that the leaves' statements are the
  kernel's, and `scopes` that the justification has exactly one fact of the step and the
  continuation exactly two.
- **Discriminating controls, refuted in Lean** (`d, x, y`; `flag = FALSE`): an omitted
  assumption (`missingSecond_invalid`, `missingFirst_invalid`); a justification without
  `Gap!Upper` or `Gap!Lower` (`justificationLower_invalid`, `justificationUpper_invalid`); a
  component leaking into the justification (`leakFirst_invalid`, `leakSecond_invalid`); `ONLY`
  in the justification, at `QED` and in a nested block (`onlyJustification_invalid`,
  `onlyQed_invalid`, `nestedOnly_invalid`); a sibling step (`sibling_invalid`, and plain `BY`
  there gives `Error.status`, since no fact of the step is in its scope). A block nested in the
  continuation has `QED`'s obligation.
- **Mis-keyed resolutions, refused** (`Error.selection`): edits of the quoted front-end result
  that drop an assumption from the step or from `QED`'s usable facts, report a component under
  `F`'s unit or under the one-assumption key `assumed`, give both assumptions one key, or report
  a component in the justification.
- **Reordered assumptions.** `ASSUME y < x + d, x < y` gives the conditional
  `H₂ => (H₁ => F)` and the components `H₂, H₁`: the client does not normalise the order, and
  the original's evidence does not bind (`reordered_differs`). Swapping the keys between the
  step's assumptions changes no obligation (`swapped_keys`): keys gate selection, and the
  components are selected all together or not at all.
- **Refused, not weakened.** The default and `LeafPolicy.sufficient` policies (`Error.status`),
  the named step's plain `QED` (`Error.status`), an undecided assumption in either position
  (`Error.premise`), `NEW` beside an ordinary assumption (`unsupportedSuffices`), a labelled
  assumption (`unsupportedLabel`), and the structured proof under `prepareLeafWith`
  (`structuredProof`).
- **Reference comparison.** `tests/semantics/tla-sequent-components/check.py` runs the pinned
  tlapm on mirrors of 27 sources: 9 visible-fact comparisons (plain, `ONLY`, nested in the
  justification, nested once and twice in the continuation, nested under `ONLY`, sibling,
  reordered, named) and 18 backend verdicts, each with the exact list of the step's readings
  (sequent, conjunction, components) that are facts of the leaf, in order. All agree.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits
python3 -I tests/semantics/tla-sequent-components/check.py --tlapm-archive PATH
```

**What is still open.** The profile supplies an import map, a lowering signature and
theorem-level `NEW` domains for one theorem. The integer client certifies leaves, labelled
assertion steps, named and unnamed `SUFFICES F` steps, named and unnamed
`SUFFICES ASSUME H₁, …, Hₖ PROVE F` steps with decided assumptions, named `CASE P` steps with a
decided condition, unnamed
`HAVE F` steps on a goal `H => G` with a decided `H` (or, opt-in, with a decided `F`, by the
exact obligation) and named `HAVE F` steps on such a goal with a decided `F`. These remain:

- **Proof forms.** Plain `BY` outside a `SUFFICES` justification or continuation or the rest
  of a `HAVE` block, `OBVIOUS`, plain `BY` in the continuation of a named
  `SUFFICES ASSUME H PROVE F`, the name of a named `SUFFICES F` after the step (tlapm: `TRUE`), plain `BY` in a named `SUFFICES F` justification
  under a policy that does not name `Origin.namedSufficient`, `SUFFICES ASSUME … PROVE` with `NEW`,
  labels or boxes, an undecided assumption, `CASE` condition or `HAVE`
  antecedent, an undecided named `HAVE` formula, plain `BY` in a named `HAVE` continuation
  under a policy that does not name `Origin.namedHad` (`LeafPolicy.namedHad`, alone or composed
  with `LeafPolicy.or`), plain `BY` after a `USE` of any other fact, unnamed `CASE`,
  `TAKE`, `WITNESS` and `PICK` under a profile.
  `resolveProof` takes a `noPrimitives` goal
  lowering, and each of these steps needs a backend rule with its own soundness proof (cut,
  case split, fresh constant). Six cuts are implemented: a labelled assertion, an
  unnamed or named `SUFFICES F` (one cut), an unnamed or named `SUFFICES ASSUME` (one list
  cut, `Steps.Statement.valid_of_sequentCut`), a named `CASE P`, an
  unnamed `HAVE F` and a named or exact unnamed `HAVE F`, which reuse the `SUFFICES ASSUME` cut
  (`Steps.Tree.valid_of_leaves`). `TAKE`, `PICK` and
  `SUFFICES ASSUME NEW` also declare constants inside the proof, which `prepareTheoremWith`
  does not yet project. This is not general proof-language support.
- **Unnamed assertion steps** (`<1> F` without a label) are not projected, as in `prepare`.
- **Theorem citations.** The integer client proves no other statement.
- **Definitions.** A profile has no folded view, so they are refused rather than unfolded.
- **Exact checker.** It is not generic in the lowering, so a profile leaf has only backend
  evidence.
- **Two front ends.** The integer bridge keeps its own projection (`Source.Leaf.leaf`), and
  both are kept. The kernel checks that they agree on `ScopedGap`.
- **Trust.** The source stage of both is compiled code whose output is quoted.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Profile.Audits
```

## Example and trust boundary

[`Examples.lean`](../../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean) parses
and lowers `Disjunction.FromEither`. Its two named module assumptions give
`A = 0 \/ B = 0` and `A /= 0 \/ C = 0`, and its local hypothesis gives
`B /= 0 \/ C = 0`. The solver refutes these three premises together with
`C /= 0`; Lean proves `Obligation.Valid` for the original goal `C = 0`.
The regressions reject a changed resolution pivot, a bare `unsat`, replay
with the local hypothesis removed, and an equality with a set operand.

The TLA+ parser uses partial executable definitions. The example follows the
existing data-lowering tests and quotes the output of preparation during Lean
elaboration, including the declaration identities, goal and hypotheses.
Source-to-quotation correspondence relies on the existing parser, resolver,
level checker, lowering and the fixture quotation code. The Alethe reader
also runs during elaboration and supplies a list of candidate proof steps.
The kernel checks the resulting obligation, its well-formed terms, the
semantic transport and every step of the refutation against assertions it
computes from the obligation. The Lean kernel and its standard axioms `propext`,
`Classical.choice` and `Quot.sound` are the logical trust base. The solver
binary, its verdict, the SMT-LIB renderer and the Alethe adapter supply
untrusted data. The audit checks the transitive axioms of the source reduction,
the backend replay theorem and the reconstructed property.

## Reproduction

The Lean pin is `leanprover/lean4:nightly-2026-11-05`, commit
`67dafde474fbaf278d6d7f822068549bf6e532fa`, and library dependencies use the
root [Lake manifest](../../../lake-manifest.json). cvc5 is the official
[1.4.2 Linux x86-64 static release](https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2),
build `282d5e0`. The archive and executable SHA-256 are pinned in the
[existing cvc5 receipt](../../../tests/alethe/cvc5-1.4.2/receipt.json).
Lean replay requires no solver installation.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Alethe.Examples \
  +Silmaril.ProofFormats.Alethe.Examples +Silmaril.ProofFormats.Alethe.RigidEquality.Examples \
  +Silmaril.Logic.Smt.SExpr.Literal.Examples +Silmaril.Logic.Reduction.Examples
CVC5=/path/to/cvc5-Linux-x86_64-static/bin/cvc5 scripts/alethe/check-fixtures.sh
```

The script regenerates the three typed traces from the pinned SMT-LIB forms.
To run cvc5 directly on the emitted bytes, set `CVC5` to the pinned executable:

```sh
export TLA_ALETHE_OUT="$(mktemp -d)"
lake env lean --stdin <<'LEAN'
import Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.ProofFormats.TLA.Alethe.Examples.RigidEquality

def exportRigidFixtures : IO Unit := do
  let some dir ← IO.getEnv "TLA_ALETHE_OUT" | throw (IO.userError "Set TLA_ALETHE_OUT")
  let out := System.FilePath.mk dir
  IO.FS.writeBinFile (out / "tla-symmetry.smt2") ⟨problem.smtlib.toArray⟩
  IO.FS.writeBinFile (out / "tla-context.smt2") ⟨contextProblem.smtlib.toArray⟩
  IO.FS.writeBinFile (out / "tla-transitivity.smt2") ⟨transitivityProblem.smtlib.toArray⟩

#eval exportRigidFixtures
LEAN

for fixture in tla-symmetry tla-context tla-transitivity; do
  "$CVC5" --dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
    --proof-check=eager --proof-alethe-res-pivots --no-proof-allow-trust --tlimit=5000 \
    "$TLA_ALETHE_OUT/$fixture.smt2" > "$TLA_ALETHE_OUT/$fixture.alethe"
  cmp "tests/alethe/cvc5-1.4.2/$fixture.alethe" "$TLA_ALETHE_OUT/$fixture.alethe"
done
```

To regenerate the recorded Boolean-abstraction proof, set `CVC5` to the pinned executable and
export the source and solver input directly from the compiled example:

```sh
export TLA_ALETHE_OUT="$(mktemp -d)"
lake env lean --stdin <<'LEAN'
import Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.ProofFormats.TLA.Alethe.Examples

def exportFixture : IO Unit := do
  let some dir ← IO.getEnv "TLA_ALETHE_OUT" | throw (IO.userError "Set TLA_ALETHE_OUT")
  let out := System.FilePath.mk dir
  IO.FS.writeFile (out / "Disjunction.tla") source
  IO.FS.writeBinFile (out / "Disjunction.smt2") ⟨problem.smtlib.toArray⟩
  IO.FS.writeFile (out / "Disjunction.expected.alethe") certificate

#eval exportFixture
LEAN

"$CVC5" --dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
  --proof-check=eager --proof-alethe-res-pivots --no-proof-allow-trust --tlimit=5000 \
  "$TLA_ALETHE_OUT/Disjunction.smt2" > "$TLA_ALETHE_OUT/Disjunction.alethe"
cmp "$TLA_ALETHE_OUT/Disjunction.expected.alethe" "$TLA_ALETHE_OUT/Disjunction.alethe"
(cd "$TLA_ALETHE_OUT" && sha256sum -c <<'SUMS'
2f1a6e9836f23e10e488c45f9c797f682495a67817ce7a39ada318be3253b5aa  Disjunction.tla
bc87a074136233b74ec91845058ba2f2678ab8bf6210c224faca356d48a8ad22  Disjunction.smt2
3cd5f3665c302675ea674c4c7bff270e1ddacf8d7887d1946698246c3f95f648  Disjunction.alethe
SUMS
)
```
