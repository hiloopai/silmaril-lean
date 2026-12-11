# From linked Lem declarations to Isabelle/HOL

For an original file, start with [source typing and realization](lem-language.md#from-a-source-derivation-to-the-three-target-rooms).
`Development.targets` at `.isabelle` keeps the ordered claims in
the induced Isabelle/HOL room. `Emission.equation_iff` relates an
open source operand to a linked equation on the model reduct.
Choosing Isabelle as the destination leaves the source selection
unchanged. See [paired selections](#compare-separately-selected-histories)
when the two backends select different bodies.

For a checked file or batch `b`, use
[`Development.Target.compileIsabelle b`](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Instances.lean).
Inspect `.equations` for named ordinary definitions and `.goals` for
selected claims. Each row carries a [Pure](isabelle-institutions.md)
formula and the binding that gives its HOL slots meaning. Constructing
the syntax requires no evaluation of polymorphic values.

* [Whole developments](../logic-hol.md#what-transfers-from-lem) compare
  entailment in HOL, HOL4 and Isabelle/HOL. The [linking tutorial](lem-link-equations.md)
  works through actual files, primitive installations and goals.
* [One shared signature](#use-one-shared-signature) handles polymorphic
  histories and installations. A stronger [ground result](#ground-histories-and-unrestricted-models)
  covers all models of the native presentation.
* [Individual terms](#compile-and-interpret) and [proof transfer](#definitions-consequence-and-proof-transfer)
  explain the component models used by that theorem.
* [Native operations](isabelle-hol.md) give alternatives to linked slots
  with proofs of agreement. [Artifact checks](lem-emitted.md) compare
  particular emitted terms with their source.

## Use one shared signature

Import [`Lem.ToIsabelle.Shared.Thms`](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Thms.lean).
Use this API when several equations and claims must refer to the **same
native constants**.

### Polymorphic histories and installations

Start with `xs := Shared.entries b`. You can append instances of saved
equations with `ToHOL.Shared.Row.instantiate`, or add typed rows for
primitive laws. Retain `inc : Shared.entries b ⊆ xs`. In
[`ToHOL.Shared.Schema`](../../../Silmaril/Logic/Lem/ToHOL/Shared/Instances.lean),
`goal inc q` locates a selected obligation and `sequent xs i` compiles
a row. The allocator needs decidable equality of resolved references,
which can be classical. It compares symbols and type arguments without
evaluating values.

The largest parameter count sets the width of the common type context.
Shorter rows use its initial coordinates. Every original assignment
extends to this context, including different default points on the same
carrier. Booleans, naturals and full function spaces keep their standard
interpretation. A parameter, list, product or instantiated nominal type
gets a nullary type operator. Its carrier comes from the assignment and
the primitive type model.

In [`ToIsabelle.Shared.Schema`](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Schema.lean),
`judgment xs i` is the Pure translation of the HOL sequent.
`assertion xs i` retains its binding for the admitted target institution.

* `project I δ` reconstructs the ordinary definitions from input table
  `I` and gives one native model for **all** rows at assignment `δ`.
  `models_iff` discharges the ordinary equations together. Additional
  assumptions must hold on that reconstruction. For instances use
  `ToHOL.Shared.law_holds` and `Row.instance_of_holds`.
* `room_entails_iff` preserves and reflects consequence in the admitted
  room. `entails_iff` makes the quantifiers explicit. For each permitted
  table, assume every premise at **every** assignment before testing the
  conclusion. `ToHOL.Shared.nonempty_iff` requires at least one permitted
  table for model existence.
* `borrow` transfers unrestricted native entailment back to Lem after
  discharge of extra assumptions. For independent native models,
  `at_model` and `admitted_iff` use [carrier and slot agreement](../../../Silmaril/Logic/Lem/ToHOL/Representation/Defs.lean)
  with one candidate table. These comparisons allow higher target
  universes. The canonical projection uses small carriers.

The [linked box test](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/SchemaTests.lean)
proves `forall y. (inside (Wrap accept)) y` and `inside (Wrap true)`
and refutes `inside (Wrap false)`. Changing the installed constructor to
ignore its argument preserves the initial guard and selector. The ordinary
equations and both requested instances still hold, but the positive
Boolean claim fails. The pinned installation policy excludes this model.
This explains why the equations alone cannot characterize admitted
consequence in general. The translation covers typed sequents in numbered
slots. It does not produce Isabelle scripts or verify the stock printer.

### Read the original source in both rooms

Import [`ToIsabelle.Shared.Whole`](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Whole.lean)
and [`Shallow.Whole`](../../../Silmaril/Logic/Lem/Shallow/Whole.lean).
After `lem_standard%` links the files, `lem_certificate%` checks the
whole schedule. [`ToHOL.Shared.Whole.Reading u`](../../../Silmaril/Logic/Lem/ToHOL/Shared/Whole.lean)
selects a goal tree from that certificate. `job u` recovers its
obligation without a second name lookup. `covers` includes every
selected obligation.

* For each permitted input, interpret the tree in the reconstructed
  model restricted to the claim's original scope. `GoalTree.Realized`
  requires standard data and lists and agreement of the expression
  forms with their supplied meanings there. `shallow_iff` (HOL) and
  `project_iff` (Isabelle/HOL) equate satisfaction at **all** pointed
  assignments with this lexical source truth.
* `rooms_iff` gives the same consequence test in both admitted rooms.
  Only the premises and conclusion require realization. Within each
  input they share a single reconstruction. Carriers and form meanings
  may vary between inputs.
* To justify installed primitives in those models, use
  [`withInputLaw` and `matched`](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean).
  `ToHOL.Shared.Whole.installation` relates the certified meaning at
  each installation to every retained slot from that scope. One witness
  works for every permitted input. The installation reader certifies
  existence without asserting uniqueness. Coverage alone does not
  justify a primitive or establish a claim.

The [checked client](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/WholeTests.lean)
imports `Wire` and instantiates `choose` at both `packet 'a` and
`bool`. It pins the initial table and the constructor batch, exhibits
a permitted input and checks the packet slot against the saved source
body. With that same input the equations, `routed` and `yes` hold,
while `no` fails. This is semantic transfer checked by Lean.

### Compare separately selected histories

Use [`Lem.CrossTarget.Inputs`](../../../Silmaril/Logic/Lem/CrossTarget/Inputs/Thms.lean)
when [two selections](lem-cross-target.md) have different jobs, import
contracts or installation policies. To transfer consequence from left
to right, supply two kinds of evidence.

1. For each build, a [`Selection`](../../../Silmaril/Logic/Lem/CrossTarget/Inputs/Defs.lean)
   picks actual obligations. Inline each history’s ordinary definitions
   with `reduce`. The resulting sentences must be the images of common
   typed matrices under the two symbol maps. This checks the complete
   contexts and terms, including dictionary arguments and instantiated
   widths. The maps preserve schemes and nominal type names. A shared
   name or family profile alone is insufficient.
2. For **each permitted right input**, find **one permitted left input**
   for all the selected premises and the conclusion. On common carriers,
   `Joint.of_slots` compares just the referenced instances at every
   pointed type assignment. For different carriers, use
   [`CoversInstances`](../../../Silmaril/Logic/Lem/Development/Primitives/Reinterpret.lean)
   from right to left for the premises and left to right for the conclusion.

`Joint.entails` transfers consequence in the linked Lem rooms.
`Joint.entails_iff` uses coverage in both directions. Compose with
each build’s target entailment law or, for the original claim trees,
its own `ToHOL.Shared.Whole.inputs_iff` and lexical realization proofs.
Neither coverage nor successful lookup establishes model existence.

The [polymorphic test](../../../Silmaril/Logic/Lem/CrossTarget/Inputs/Tests.lean)
proves consequence and exhibits models on both sides despite disagreement
at an unused instance. Adding one Isabelle input makes both premises true
and the conclusion false. Each premise separately still has a HOL partner
that also matches the conclusion. No single partner works for both.

### Ground histories and unrestricted models

The [two-file test](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Tests.lean)
links a Boolean identity, `twice x = A.keep (A.keep x)` and a higher-order
consumer. Ten occurrences use exactly three slots. The defining equations
entail `apply A.keep`. One model satisfies this goal and `twice true`
and refutes `twice false`. Compiling just the second file with `A.keep`
as a free input loses the first entailment. A countermodel assigns
the constant false function to `A.keep`.

1. Run the [syntax checks](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Check.lean)
   on the checked build `b`. Prove `ok : Shared.simple b` and
   `Development.installs b.files.extension = false`. The simple check
   requires zero type parameters on every row and referenced scheme.
   Locals, lambda domains and slots may use Booleans, naturals and
   full function spaces over them. Naturals use the standard HOL
   individual carrier. No symbol value is evaluated.
2. Set `g := Shared.ground_of_simple ok`. The [compiler](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Syntax.lean)
   keeps the original labels and resolved references. `(Shared.layout g).valid`
   certifies the HOL signature. `Shared.presentation g` adds only the
   defining equations to [`Native.theory`](isabelle-hol.md#what-the-theory-presents).
   With the [shallow syntax](lem-shallow.md) in scope, use
   `Shared.Goal.ofNamed b (lem_goal% b ["B", "yes"])` to select a goal.
3. For free initial inputs use `Readback.unrestricted ok`. For a fixed
   contract, `Readback.ofDefinitions` checks that all referenced symbols
   were defined in the build and requires the initial runtime to be admitted.
   `adapted_iff` packages this case for the Standard linker.

[`expand_admitted`](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Translation.lean)
expands **each** admitted source interpretation once. Ground rows alone
suffice in this direction. In reverse, the [decoder](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Slots.lean)
copies the declared slot values into a background interpretation and
leaves every other address unchanged. An address includes the symbol,
scheme and complete pointed argument vector. The general [`Readback`](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Rooms.lean)
permits ground uses of polymorphic imports if distinct references have
distinct addresses there. Its input contract must allow changes at the
used input addresses. Reading an individual model with opaque carriers
requires explicit bijections. The all-model result uses no opaque types.

`Readback.admitted_iff` derives admission from the native equations.
`consistent` witnesses joint model existence, and `outcomes_iff`
equates the possible truth assignments to the entire goal list.
`hol_entails_iff` and `entails_iff` allow any subset of the goals as
premises in the same signature. The latter composes with the
[HOL-to-Pure comorphism](../../../Silmaril/Logic/Isabelle/Logics/HOL/Thms.lean).
These are semantic results in small standard models. The model maps
use classical equality and choice. The proof covers typed syntax with
numbered slots. It neither generates prover derivations nor verifies
the external printer, which renames `apply` to `apply0` in this example.

## Use the shallow API

Import [`Isabelle.HOL.Shallow.Thms`](../../../Silmaril/Logic/Isabelle/HOL/Shallow/Thms.lean).
A `Quote` pairs a Lean proposition with one well-formed Pure formula and
proves their equivalence at every valuation in every expanded object model.
Use [`HOLLight.Shallow.Quote`](../../../Silmaril/Logic/HOLLight/Shallow/Defs.lean)
for object terms, including lambda, application, equality and quantifiers.
`Quote.eq` expresses Pure equality. Applying `isa_prop%` to an object
equality expresses a Boolean comparison under the judgment.

For example, write `isa%[S | ⋀x :: bool. x ⟹ x = True]` using the
[quotation syntax](isabelle-quotations.md#try-both-backends).
[`eqTrue_valid`](../../../Silmaril/Logic/Isabelle/HOL/Shallow/Examples.lean)
builds this judgment with the individual constructors and uses
`Quote.valid_iff` to prove validity in arbitrary model universes.
`Quote.sound` takes a Pure derivation over `Isabelle.HOL.axioms` and truth
of the local hypotheses at the valuation of the conclusion.

## Compile and interpret

Import [`Lem.ToIsabelle.Thms`](../../../Silmaril/Logic/Lem/ToIsabelle/Thms.lean).
Names in this section are relative to `Silmaril.Logic.Lem.ToIsabelle`.

| Input | Output | Guarantee |
| --- | --- | --- |
| Intrinsic `Core.Term` named `t` | `(fits t).checked` or `(fits t).quote` | `Frame.Fits.denote` and `eval_iff` preserve and reflect the value |
| `Core.Sentence` named `p` | `translate p` | `satisfaction` covers all type assignments and locals |
| Declaration `c` at scheme `s` in `defs` | `Declaration.equation defs s c` | `extension_iff` characterizes the unique extension by all such equations |

The [adapter](../../../Silmaril/Logic/Lem/ToIsabelle/Defs.lean) calls
the [shared HOL compiler](lem-targets.md) at the depth of the local context. It keeps
de Bruijn indices, lambdas, applications and Boolean literals. A local
`letIn` is an application of a lambda. The head of the ambient context
is the innermost Pure binder. A `Frame` pairs a `Lem.ToHOL.Layout`
with a `Binding` containing one resolved reference per constant slot. `frame t` allocates slots in traversal
order. For a shared signature, `L.Fits k t` checks type coverage and the
consecutive occurrences starting at `k`. Separate occurrences may refer
to the same symbol. The signature is valid and the generated term is typed.

**Specialization matters.** Each reference retains its scheme and explicit
type arguments. Lem takes *pointed* small types as arguments. Even two
assignments with carrier `Bool` can yield different primitive results
(`Examples.different_points`). Mapping both to a single polymorphic HOL
constant that depends only on the carrier would lose this distinction.

Every slot has a monomorphic HOL scheme. Booleans and functions
translate structurally. Built-in naturals use HOL's `ind`, interpreted
by lifted naturals in the standard model. Parameters, lists, products and
saturated nominal types are opaque nullary type operators indexed by the
complete source syntax, including numeric arguments. `ty_inj` separates
distinct covered types within a frame. [`encode`](../../../Silmaril/Logic/Lem/ToIsabelle/Model.lean)
lifts Booleans and naturals and keeps the carriers of opaque types.
The native table API uses small naturals. `representation` and
`encode_native` relate its values to the deep carriers, using the inverse
bijection for function inputs. The Lem bridge uses universe zero.
Source parameters, nominal type interpretations and model tables still vary.

`Frame.model` installs only the instantiated primitives.
`Frame.Fits.represents` supplies the structural evidence for the common
compiler's typing and evaluation theorems. Related environments agree on each displayed local, and
every environment on either side has a related one. For terms of the same
type, [`Frame.Fits.equal_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Assertions.lean)
reflects HOL equality even at function types. Replacing a resolved Lem
comparator by built-in equality requires the instance law in
`equal_application_iff` that its Boolean result recognizes equality.
The [native equality and product laws](isabelle-hol.md#equality-and-products)
characterize this obligation for a selected class method and for a
comparison using separate methods on the two components of a pair.
The [parsed Eq clients](isabelle-hol.md#transfer-to-parsed-library-clients)
discharge it for the Isabelle overrides using the library's full predicate
interpretation. They transfer a Pure congruence proof to a function-valued
example and refute a false assertion in the pinned development room.

## Two ways to close the same assertion

The [family construction](../../../Silmaril/Logic/Lem/ToIsabelle/Family.lean)
uses `Targets.Family.expanded` and `post`. The Isabelle/HOL expansion
of each component sets the judgment to Boolean truth. Forgetting the
judgment gives back the original standard HOL model.

| Comorphism | Action on sentences |
| --- | --- |
| `fromHOL` | Applies `Isabelle.HOL.sequentCorridor` to arbitrary linked sequents, currying local hypotheses as Pure implications |
| `viaHOL` | Composes `Lem.ToHOL.lower` with `fromHOL`. The sequent has no local hypotheses. Validity quantifies over the compiler's free names |
| `lower` | Uses explicit Pure binders for the same context, layout and binding |
| `comorphism` | Composes `lower` with `nativePresentation`, exposing `Judgment` and `Table` |

[`open_names`](../../../Silmaril/Logic/Lem/ToIsabelle/Comparison.lean)
opens only ambient indices, leaving object lambdas intact. Substitution
gives the exact HOL compiler term. `valid_compare` proves equality of
validity for the two closures in **every Pure model**, even with an arbitrary
judgment. This compares closed validity, which quantifies over valuations.
The two formulas can differ syntactically. `viaHOL_iff` specializes the
comparison to the induced family. For a custom allocator, `validated_iff`
takes a `Lem.ToHOL.Represents` derivation and context coverage.
`entails_of_sequent_proof` also checks each premise against the same binding.

`viaHOL_eq_lowerVia` identifies the composite with the generic
representation-based `Lem.ToHOL.lowerVia`. For two terms of the same
type, `pairFrame` uses `Lem.ToHOL.Equation.layout` and `binding`.
`equation_compare` proves the corresponding validity equivalence in
every Pure model, including for equations between functions. Thus
`Target.hol.post ToIsabelle.fromHOL` and `Target.isabelle` in
`Lem.Development` agree on the truth of the linked rows when evaluated
from the same interpretation. Only the sequent route literally applies
the [HOL sequent embedding](isabelle-institutions.md#the-isabellehol-fragment).

An **independent** Isabelle/HOL model can live in a larger universe
than the source. `represented_valid` and `represented_equation` take
a [`Representation`](../../../Silmaril/Logic/Lem/ToHOL/Representation/Defs.lean)
at one assignment. It gives carrier bijections respecting Booleans and
application, and checks the primitive at each linked slot. The four
schemas fix the judgment. For `entails_of_realizable_proof`, every
source model of the premises must have such a realization at each
assignment satisfying all the additional HOL sequent premises together.

## Definitions, consequence and proof transfer

[Each equation](../../../Silmaril/Logic/Lem/ToIsabelle/Declarations.lean)
uses slot zero for the fresh name and slots from one for the body over the
old fragment. The equation compares complete values, including functions.
`value` reads the denotation of the checked target body. This mathematical
operation is noncomputable. `decode_extend` shows that installing the
result agrees with `Core.Definitions.extend` at every parameter assignment.
`entails_defined_iff` allows both the premises and the conclusion to use
the new names.

The [institution](../../../Silmaril/Logic/Lem/ToIsabelle/Institution.lean)
uses the following two scopes for consequence.

* **Coherent family.** A `Target` gives one interpretation of nominal types
  and one table of native primitive values at each pointed assignment.
  A `Judgment` carries arbitrary closed Pure syntax over a frame.
  Satisfaction tests the formula in the existing Isabelle/HOL room at
  every assignment. Fragment maps relink the frame, keep its deep indices
  fixed and restrict the table. The comorphism has the identity functor on
  fragment signatures, natural sentence and model maps, and the satisfaction
  law. `expand` and `restrict` are inverse on interpretations.
  `entails_iff` compares Core and target consequence.
  `Development.isabelle_entails` does the same with the history and
  its import contract in force. Premises and goals may use different
  frames and have different numbers of parameters.
* **One Isabelle/HOL room.** `entails_of_room` and `entails_of_derives`
  transfer a room consequence or a `Pure.Derives` certificate to semantic
  consequence in Lem. Premises and conclusion must fit the same frame and
  parameter list. Their local contexts can differ. `holds_of_derives`
  accepts other target premises if they are valid at every specialization
  of the given interpretation. The reverse inference can fail for
  [independently interpreted slots](../../../Silmaril/LogicGraph/Consequence/Isabelle/Defs.lean).
  [`Targets.Family.entails_at_iff`](../../../Silmaril/Logic/Lem/Targets/Thms.lean)
  gives a sufficient hypothesis for both directions at a fixed binding.

[The Lean examples](../../../Silmaril/Logic/Lem/ToIsabelle/Examples.lean)
check both nested binders in `keep`, its equation, specialization to
Booleans and the result of `keep true false`. The tree `Examples.specialize`
instantiates `⋀x. Trueprop (P x)` at `True`. Its
[`Derivation.Proof.derives`](../../../Silmaril/Logic/Isabelle/Derivation/Thms.lean)
certificate transfers the conclusion to Lem. The constant true predicate
satisfies the premise. The constant
false predicate refutes the conclusion when the premise is absent.

```sh
lake build --wfail +Silmaril.Logic.Lem.ToIsabelle.Audits
```

## Linked files and groups

[`Source`](../../../Silmaril/Logic/Lem/ToIsabelle/Source.lean) connects
the [Lem linker](lem-elaboration.md) to the native tables.
`world_extend` commutes with one definition step. `claim_valid_iff`
identifies validity in the linked model with the claim's Boolean value.
`claim_of_derives` transfers a Pure proof once its extra premises have
been established in that model.

[`Parsed.verified`](../../../Silmaril/Logic/Lem/ToIsabelle/Parsed/Thms.lean)
checks `linkSources .isabelle` on these two files, supplied in reverse
dependency order.

| File | Declarations |
| --- | --- |
| `a.lem` | `let echo (x : bool) = x` |
| `use.lem` | `import A` followed by `lemma yes : A.echo true` |

The [statement and proof tree](../../../Silmaril/Logic/Lem/ToIsabelle/Parsed/Defs.lean)
tie the slot to the symbol under `["A", "echo"]` and the conclusion to
`["Use", "yes"]`. The definition supplies `⋀x. Trueprop (x = echo x)`.
The proof instantiates at true, reflects object equality into Pure
equality and substitutes in the judgment of true. The theorem gives
the value of the source claim and validity of its translation for every
nominal type interpretation. The claim label supplies no assumption.

[`ParsedRelation.verified`](../../../Silmaril/Logic/Lem/ToIsabelle/ParsedRelation/Thms.lean)
parses this file and links its sole declaration for Isabelle with
`Indreln.Source.linkDecl`.

```lem
indreln [flip : bool -> bool -> bool]
  seed : forall. true ==> flip false true
  and step : forall x. flip false x ==> flip x false
```

The theorem checks `Pairs.flip` and its monomorphic, binary Boolean
signature. Its inlined Isabelle judgment is valid at `(true, false)`
and invalid at `(true, true)` in the induced model. The first query
uses both clauses. Ground search succeeds on both queries with fuel
two. The second result is empty. A search error cannot justify a
negative answer. [`check_query_iff` and `check_valid_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Witness.lean)
relate Trueprop to the existence of a finite checked witness for any
linked block with decidable tuple equality. For a universally closed
query, each assignment of the locals can have a different witness.
`check_represented_iff` gives the same criterion in any fragment model
whose reduct represents the primitives of the inlined body.

The [group examples](../../../Silmaril/Logic/Lem/ToIsabelle/Groups.lean)
start with typed groups constructed in Lean.

* [Recursive functions](lem-recursion.md) use a shared frame for each
  pattern and body. `clause_translation` identifies the existing clause
  judgment with its family assertion. With the auxiliary primitives fixed,
  `Group.isabelle_iff` characterizes satisfaction without a termination
  hypothesis. `recursive_extension` requires totality at every assignment
  to obtain a unique extension over the old model. The structural check
  supplies it for mutual parity.
* [Positive relations](lem-indreln.md) compile to ordinary Core predicates.
  [`predicate_value` and `query_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Indreln.lean)
  use the generated data operations and **full** quantification over candidate
  predicates. Multiplication uses the preceding addition block. Its
  translated body holds exactly when `a * b = c`, including a negative
  test at `(3, 4, 7)`. The declared `Indreln2.nat` and built-in `nat`
  have distinct target types even when both use Lean's `Nat`.

## Check against the upstream backend

[Lem at 3802cb04](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3804-L3831)
uses `definition` for simple nonrecursive bindings. Its
[equality mappings](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L78)
and [Boolean instance](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L275-L278)
explain the generated `⟷`. Isabelle2026's
[HOL.thy](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOL.thy)
declares `Trueprop :: bool ⇒ prop` and object equality at lines 90–93,
abbreviates Boolean equality by `⟷` at lines 184–186 and states
`eq_reflection` at line 722.

In an empty directory, save this as `Bindings.lem`.

```lem
open import Basic_classes
let keep x = (fun y -> x)
let selected = keep true false
let agrees = keep true false = true
```

Save this as `Check.thy`.

```isabelle
theory Check imports Bindings begin

lemma keep_first: "keep x y = x"
  by (simp add: keep_def)

lemma selected_true: "selected"
  by (simp add: selected_def keep_def)

lemma agrees_true: "agrees"
  by (simp add: agrees_def keep_def)

lemma specialize: "(\<And>x. P x) \<Longrightarrow> P True"
  by assumption

thm_oracles keep_first selected_true agrees_true specialize
end
```

Set `LEMLIB` to the pinned checkout's library directory, and put the
corresponding `lem` and `isabelle` executables on the search path.

```sh
export LEMLIB
echo 'session LemBindings = HOL + theories Check' > ROOT
lem -isa -outdir . -auxiliary_level none "$LEMLIB/bool.lem" "$LEMLIB/basic_classes.lem" Bindings.lem
isabelle build -D . -o quick_and_dirty=false -o skip_proofs=false
```

Lem warns that `y` is unused. Isabelle2026 accepted the unedited
generated theories. All four lemmas have the stated propositions,
no hidden hypotheses and no transitive oracles. Only `specialize` has
an explicit premise. The generated `Bindings.thy` has SHA-256
`769f06177d7ee29f1a088b186d71a8395ad596e2c6b00ae4c62772b6cbeaf73e`.
It declares a polymorphic `keep x = (λy. x)`. The Lean bridge
uses equations on the entire function and a family of finite signatures.

For the two linked files above, run `lem -isa -outdir . a.lem use.lem`.
Isabelle2026 accepts `A.thy` and `Use.thy`. The generated `by auto` in
`UseAuxiliary.thy` leaves `A.echo True` unproved. A theory importing `Use`
proves it with `by (simp add: A.echo_def)`.

For the `flip` example, save the source as `pairs.lem` and run
`lem -isa -outdir . pairs.lem`. In a theory importing the unedited
`Pairs.thy`, Isabelle2026 checks both queries.

```isabelle
lemma forward: "Pairs.flip True False"
  by (rule flip.step, rule flip.seed)

lemma distinct: "Pairs.flip x y \<Longrightarrow> x \<noteq> y"
  by (induct rule: flip.induct) simp_all

lemma negative: "\<not> Pairs.flip True True"
  using distinct by blast
```

The same backend renames the declared type in
[`indreln2.lem`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln2.lem)
to `nat0` and emits two `inductive` declarations. This spelling is
backend-specific. The Lean binding retains the qualified source identity.

## Fidelity limits

The [mathematical lowering](../logic-hol.md#what-transfers-from-lem)
applies to every checked history. Reading a goal as the original source
expression additionally requires [lexical and primitive laws](lem-link-equations.md#compare-the-output-to-source-expressions).
An opaque type or a resolved name by itself gives no Isabelle library law.
Even a checked datatype can be [rejected by the stock package](isabelle-hol.md#indexed-client-and-printer-checks).

The [Pure kernel](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/Pure/thm.ML)
checks certified terms, performs conversion and tracks sorts. The Lean
certificate for `specialize` models universal elimination by typed,
capture-avoiding substitution. The computed definition examples use
semantic preservation. They leave the correctness of Lem's text generator
and Isabelle's parser, packages, tactics and kernel open.
See the [scope of the Pure deduction rules](isabelle-institutions.md#boundaries-and-sources).
