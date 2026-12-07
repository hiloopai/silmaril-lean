# Alethe replay for constant-level TLA+ obligations

Start with an obligation from [`ProofFrontEnd.prepare`](tla-proof-front-end.md).

1. **Source reduction.** `TLA.Smt.admit` captures successful encoding of the
   obligation. `TLA.Smt.reduction model` uses `SoundReduction.ofList` to emit
   one backend obligation, the list of premises and the negated goal as
   `SE` trees. Backend validity is `Refutation.Unsat Resolution.Holds`.
   TLA+ supplies `valid_of_refutes` to prove the reduction for every data
   interpretation. [TLA+ encoder and reduction](../../Silmaril/Logic/Temporal/TLA/Smt/Thms.lean)
2. **Certificate production.** Render `Problem.smtlib` with the existing
   S-expression writer and pass those bytes to an external proof-producing
   cvc5. Save its Alethe output. The solver and the renderer supply data to
   replay.
3. **Checked theorem.** `Alethe.readProof` translates the external output
   into candidate indexed proof lines. `Alethe.finish` checks those lines on
   the backend obligation's own assertions. `Alethe.finish_unsat` yields
   backend validity, which `SoundReduction.certify` lifts to
   `obligation.Valid model`. The example quotes the translated lines so the
   kernel can reduce replay directly. [Generic Alethe checker](../../Silmaril/ProofFormats/Alethe/Thms.lean)
   · [Generic reduction API](verification-reductions.md)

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
repository's existing [propositional resolution checker](formal-rows.md#alethe-a-propositional-fragment-with-real-cvc5-proofs-silmarilproofformatsalethe).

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
for `SoundReduction.certifyChecked`. [Backend](../../Silmaril/Logic/Consequence/Resolution/RigidEquality/Thms.lean)
· [Alethe adapter](../../Silmaril/ProofFormats/Alethe/RigidEquality/Defs.lean)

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
[Encoder and soundness](../../Silmaril/Logic/Temporal/TLA/Smt/RigidEquality/Thms.lean)

The parsed `Symmetry.Swap` obligation regenerates the same disequality
reversal as `p4` using its emitted symbols. `Context.FromEither` exercises
the Boolean connectives with two named module assumptions and two local
hypotheses. The examples compare the emitted SMT-LIB forms with both pinned
inputs, read each trace against the emitted assertions, and kernel-check
the proof lines on those assertions. Regression checks cover source
renaming, removed hypotheses, and rejection of a reversed identity table
even when the emitted SMT assertion trees coincide.
[Examples](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Symmetry trace](../../tests/alethe/cvc5-1.4.2/tla-symmetry.alethe)
· [Context trace](../../tests/alethe/cvc5-1.4.2/tla-context.alethe)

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
[Example](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Pinned SMT-LIB forms](../../tests/alethe/cvc5-1.4.2/tla-transitivity.smt2)
· [Full cvc5 trace](../../tests/alethe/cvc5-1.4.2/tla-transitivity.alethe)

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
[Erasure](../../Silmaril/Logic/Consequence/Resolution/Erasure/Thms.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Erasure/Examples.lean)
· [Fixtures and receipt](../../tests/erasure/cadical-2.1.3/receipt.json)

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
[Typed encoding](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Thms.lean)
· [Source projection](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Defs.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Integer/Examples.lean)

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
the shared front end, [below](#lowering-profiles-of-the-shared-front-end), as is an unnamed
`SUFFICES F`), other `SUFFICES` forms, `CASE`, `DEF` or
definitions in scope. The scoping rules are shared (next section), and the same leaf can
also be resolved by `ProofFrontEnd` itself under the integer lowering profile
([below](#lowering-profiles-of-the-shared-front-end)). Certificates are supplied. The
semantics is the tagged-value `Policy` interpretation, as above.
[Leaf seam](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Leaf/Thms.lean)
· [Leaf front end](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Leaf/Defs.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Integer/Leaf/Examples.lean)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Leaf.Audits
```

## Shared leaf scoping

[`LeafScope`](../../Silmaril/Logic/Temporal/TLA/LeafScope/Defs.lean) holds the
rules that decide which facts a leaf may use. It has no term language and reads
no syntax beyond fact names. `ProofFrontEnd` and the integer `BY ONLY` adapter both
use it, and a future backend can too:

| Rule | `LeafScope` | `ProofFrontEnd` | Integer leaf |
| --- | --- | --- | --- |
| Citation names (`f`, `P!…!Q`, `<n>l`; anything else refused) | `Name.ofCitation` | `Names.fact` | `Source.Leaf.citations` |
| `T!lab` names only a labelled hypothesis of the theorem being proved | `citesHypothesis` | `Names.fact` | `Citation.names` |
| A citation names exactly one fact | `lookupUnique`, `checkCitations` | hypothesis citations | `ByOnly.check` |
| Domains survive `ONLY`; facts that must be cited need a citation; `USE`d facts and `PICK` bodies are dropped by `ONLY` | `Retention`, `usable` | `Scope.usable` (`select`) | `ByOnly.usable` (`usableFacts`) |

[`Thms`](../../Silmaril/Logic/Temporal/TLA/LeafScope/Thms.lean) proves what
the rules guarantee. Selection never adds a premise (`usableFacts_sublist`,
`mem_select`). Under `ONLY`, every kept fact is cited or is a declaration domain
(`mem_usableFacts_only`, `mem_select_only`). `T!lab` names only the theorem's own
labelled hypothesis (`names_hypothesis`). A checked citation list names exactly
one fact per citation (`checkCitations_ok`).

`ProofFrontEnd` behaves as before. Its fact order (citations, then `USE`d facts,
then `PICK` bodies, then domains) and its diagnostics are unchanged, and so is its
reading of plain `BY` (citations plus `USE`d facts). Module assumptions are still
not implicitly usable, unlike tlapm. Its example suite runs unchanged.

[The two-client example](../../Silmaril/ProofFormats/TLA/LeafScope/Examples.lean)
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

**The integer client.** [`Smt.Integer.Profile`](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Profile/Defs.lean)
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

[The example](../../Silmaril/ProofFormats/TLA/Integer/Profile/Examples.lean) runs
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

[`Smt.Integer.Steps`](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Steps/Defs.lean) is the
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

[The structured example](../../Silmaril/ProofFormats/TLA/Integer/Steps/Examples.lean) proves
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

Only this form is added. A named `SUFFICES` is still refused by the projection
(`unsupportedSuffices`), because the profile does not model what its name denotes later (§7.6.2).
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

[The `SUFFICES` example](../../Silmaril/ProofFormats/TLA/Integer/Suffices/Examples.lean)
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
  - Citing `<1>1` in the justification gives `stepNotInScope`, and a named `SUFFICES` gives
    `unsupportedSuffices`.
  - A step of the justification's proof is out of scope at `QED`.
  - A `USE` inside the justification does not reach `QED`, while one in the block does.
  - A nested `SUFFICES` assertion is a fact of its own justification only.
  - An earlier step is in scope in both parts.
- **Defaults.** `prepareLeafWith` still refuses the structured proof.
  `SUFFICES ASSUME NEW … PROVE` and `CASE` are still `unsupportedStep`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Suffices.Audits
```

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

[The plain-`BY` example](../../Silmaril/ProofFormats/TLA/Integer/PlainSuffices/Examples.lean)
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
  - a named `SUFFICES` (`unsupportedSuffices`);
  - `SUFFICES ASSUME NEW … PROVE` (`unsupportedStep`);
  - a boxed `SUFFICES [](…)` (`actionOrTemporal`).

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Audits
```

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

[The example](../../Silmaril/ProofFormats/TLA/Integer/SequentSuffices/Examples.lean) proves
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
  - Two assumptions, a `NEW` assumption and a named step give `unsupportedSuffices`.
  - A label gives `unsupportedLabel`.
  - `DEF` gives `definitionNotInScope`.
  - `[](…)` gives `actionOrTemporal`.
  - A `USE`d fact under plain `BY` gives `Error.selection`.
  - `x * y < 3` gives `Error.premise`.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits
```

**What is still open.** The profile supplies an import map, a lowering signature and
theorem-level `NEW` domains for one theorem. The integer client certifies leaves, labelled
assertion steps, unnamed `SUFFICES F` steps and unnamed `SUFFICES ASSUME H PROVE F` steps
with one decided assumption. These remain:

- **Proof forms.** Plain `BY` outside a `SUFFICES` justification or continuation, `OBVIOUS`,
  named `SUFFICES`, `SUFFICES ASSUME … PROVE` with `NEW`, labels, boxes or several
  assumptions, an undecided assumption, `CASE`, `HAVE`,
  `TAKE`, `WITNESS` and `PICK` under a profile. `resolveProof` takes a `noPrimitives` goal
  lowering, and each of these steps needs a backend rule with its own soundness proof (cut,
  case split, fresh constant). Three cuts are implemented: a labelled assertion, an
  unnamed `SUFFICES F` and an unnamed `SUFFICES ASSUME H PROVE F`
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

[`Examples.lean`](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean) parses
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
root [Lake manifest](../../lake-manifest.json). cvc5 is the official
[1.4.2 Linux x86-64 static release](https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2),
build `282d5e0`. The archive and executable SHA-256 are pinned in the
[existing cvc5 receipt](../../tests/alethe/cvc5-1.4.2/receipt.json).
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
