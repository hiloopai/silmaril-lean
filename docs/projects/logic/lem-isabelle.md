# From linked Lem declarations to Isabelle/HOL

A [Lem core](lem-core.md) term compiles to checked HOL object syntax.
A Boolean assertion becomes a [Pure](isabelle-institutions.md) sentence
by applying `Trueprop` and binding its locals. A nonrecursive definition
becomes a named equation. These outputs can be inspected without running
a model. The semantics uses the existing full-function HOL models.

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

The [compiler](../../../Silmaril/Logic/Lem/ToIsabelle/Defs.lean) keeps
de Bruijn indices, lambdas, applications and Boolean literals. A local
`letIn` is an application of a lambda. The head of the ambient context
is the innermost Pure binder. A `Frame` records the required types and one
resolved reference per constant slot. `frame t` allocates slots in traversal
order. For a shared signature, `L.Fits k t` checks type coverage and the
consecutive occurrences starting at `k`. Separate occurrences may refer
to the same symbol. The signature is valid and the generated term is typed.

**Specialization matters.** Each reference retains its scheme and explicit
type arguments. Lem takes *pointed* small types as arguments. Even two
assignments with carrier `Bool` can yield different primitive results
(`Examples.different_points`). Mapping both to a single polymorphic HOL
constant that depends only on the carrier would lose this distinction.

Instead, every slot has a monomorphic HOL scheme. Boolean and function
types translate structurally. Parameters, naturals, lists, products and
saturated nominal types are opaque nullary type operators indexed by the
complete source syntax, including numeric arguments. `ty_inj` separates
distinct covered types within a frame. [`encode`](../../../Silmaril/Logic/Lem/ToIsabelle/Model.lean)
lifts Booleans, transports functions by a bijection on each side and retains
the exact carriers of the opaque types. The Lem bridge uses universe zero.
Source parameters, nominal type interpretations and model tables still vary.

`Frame.model` installs only the instantiated primitives. The proof is by
induction on the expression, including surjectivity of the domain encoding
at a lambda. Related environments agree on each displayed local, and
every environment on either side has a related one. For terms of the same
type, [`Frame.Fits.equal_iff`](../../../Silmaril/Logic/Lem/ToIsabelle/Assertions.lean)
reflects HOL equality even at function types. Replacing a resolved Lem
comparator by built-in equality requires the instance law in
`equal_application_iff` that its Boolean result recognizes equality.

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
  There is no converse theorem for the unrestricted room.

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
It declares a polymorphic `keep x = (λy. x)`. The Lean bridge instead
uses equations on the entire function and a family of finite signatures.

## Fidelity limits

The source is the resolved total core. Parsing, name resolution, overload
selection, recursion and printing Isar are outside this translation.
Opaque types receive no Isabelle library laws. The symbol for choice and
the encodings of Boolean operations come from the HOL Light object language.

The [Pure kernel](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/Pure/thm.ML)
checks certified terms, performs conversion and tracks sorts. The Lean
certificate in this example models universal elimination by typed,
capture-avoiding substitution. The computed definition examples use the
semantic preservation theorem. They do not replay Isabelle's `simp` proof
or certify its definition package, kernel, parser or Lem's text generator.
See the [scope of the Pure deduction rules](isabelle-institutions.md#boundaries-and-sources).
