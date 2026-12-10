# From linked Lem declarations to Isabelle/HOL

A [Lem core](lem-core.md) term compiles to checked HOL object syntax.
A Boolean assertion becomes a [Pure](isabelle-institutions.md) sentence
by applying `Trueprop` and binding its locals. A nonrecursive definition
becomes a named equation. These outputs can be inspected without running
a model. The semantics uses the existing full-function HOL models.

For [native Isabelle/HOL object terms and a parsed equality proof](isabelle-hol.md),
use `Lem.ToIsabelle.Boolean`. It compiles resolved Bool operations
without user constants. `Inlined.compare` proves agreement with the
general compiler described here. The native theory admits the same
standard models as the four-rule presentation used below.

## Use the shallow API

Import [`Isabelle.HOL.Shallow.Thms`](../../../Silmaril/Logic/Isabelle/HOL/Shallow/Thms.lean).
A `Quote` pairs a Lean proposition with one well-formed Pure formula and
proves their equivalence at every valuation in every expanded object model.
Use [`HOLLight.Shallow.Quote`](../../../Silmaril/Logic/HOLLight/Shallow/Defs.lean)
for object terms, including lambda, application, equality and quantifiers.
`Quote.eq` expresses Pure equality. Applying `isa_prop%` to an object
equality expresses a Boolean comparison under the judgment.

```lean
module
import Silmaril.Logic.Isabelle.HOL.Shallow.Thms

open Silmaril.Logic
open scoped Silmaril.Logic.Isabelle.HOL.Shallow

-- ⋀x :: bool. Trueprop x ⟹ Trueprop (x = True)
noncomputable def quoted (S : Institution.Metatheory.HolSig) :=
  let wf : HOLLight.Ty.bool.WellFormed S.sig.tyOps := trivial
  let x := HOLLight.Shallow.Quote.bvar.{0} (sig := S.sig) (Γ := [.bool]) 0 rfl wf
  let eq := HOLLight.Shallow.Quote.eqConst (sig := S.sig) (Γ := [.bool]) wf
  isa_all% wf (isa_prop% x ⟹ᵢ isa_prop% (isa_app% eq [x, HOLLight.Shallow.Quote.truth]))
```

[The example proof](../../../Silmaril/Logic/Isabelle/HOL/Shallow/Examples.lean)
uses `Quote.valid_iff` to establish validity in arbitrary model universes.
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
every Pure model, including for equations between functions.

An **independent** Isabelle/HOL model can live in a larger universe
than the source. `represented_valid` and `represented_equation` take
a [`Representation`](../../../Silmaril/Logic/Lem/ToHOL/Representation/Defs.lean)
at one assignment. It gives carrier bijections respecting Booleans and
application, and checks the primitive at each linked slot. The four
schemas fix the judgment. For `entails_of_realizable_proof`, every
source model of the premises must have such a realization at each
assignment satisfying all the additional HOL sequent premises together.

For low-level clients, `term X k t` now takes the typed `Core.Term` directly.
Construct a `Frame` from a layout and binding, or use `frame` and
[`pairFrame`](../../../Silmaril/Logic/Lem/ToIsabelle/Equations.lean).
Raw slot and type indices depend on the layout.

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
  law. Restriction and expansion are inverse. `entails_iff` preserves and
  reflects consequence for arbitrary premise sets.
* **One Isabelle/HOL room.** `entails_of_room` and `entails_of_derives`
  transfer a room consequence or a `Pure.Derives` certificate to semantic
  consequence in Lem. Premises and conclusion must fit the same frame and
  parameter list. Their local contexts can differ. `holds_of_derives`
  accepts other target premises if they are valid at every specialization
  of the given interpretation. A general HOL model of this signature can
  interpret repeated slots independently or choose other data carriers.
  The [graph counterexample](../../../Silmaril/LogicGraph/Consequence/Isabelle/Defs.lean)
  links both Boolean slots to one primitive. The first then entails the
  second. An unrestricted model assigning true and false refutes that
  implication. `Targets.Family.entails_at_iff` gives a sufficient
  theory-coverage hypothesis for reflection at a binding.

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
end
```

Set `LEMLIB` to the pinned checkout's library directory, and put the
corresponding `lem` and `isabelle` executables on the search path.

```sh
export LEMLIB
echo 'session LemBindings = HOL + theories Check' > ROOT
lem -isa -outdir . -auxiliary_level none "$LEMLIB/bool.lem" "$LEMLIB/basic_classes.lem" Bindings.lem
isabelle build -D .
```

Lem warns that `y` is unused. Isabelle accepted the unedited theories and
all four lemmas. The generated `Bindings.thy` has SHA-256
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

The general compiler starts with typed Core. The import and relation examples use the
file linker and the separate hook for inductive declarations. Parity and
Peano multiplication start from typed groups. These examples do not
verify Isabelle's function or inductive packages, the whole Lem front
end or the Isar generator.
Opaque types receive no Isabelle library laws. The
[native object API](isabelle-hol.md#what-the-theory-presents) explains
which definitions are shared with HOL Light, the distinct expansion of
conjunction, and the use of selection on the unique conditional branch.

The [Pure kernel](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/Pure/thm.ML)
checks certified terms, performs conversion and tracks sorts. The Lean
certificate in this example models universal elimination by typed,
capture-avoiding substitution. The computed definition examples use the
semantic preservation theorem. They do not replay Isabelle's `simp` proof
or certify its definition package, kernel, parser or Lem's text generator.
See the [scope of the Pure deduction rules](isabelle-institutions.md#boundaries-and-sources).
