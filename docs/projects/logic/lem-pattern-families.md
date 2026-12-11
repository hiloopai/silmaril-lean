# Checking Lem constructor families

A `pattern_match` declaration names existing values and, optionally, a
case function. Registering it proves no equations. Use
[`Directives.Family.Thms`](../../../Silmaril/Logic/Lem/Directives/Family/Thms.lean)
to check the names and types at the original source site, generate
constructor equations, and justify a case split in the **same model**
as the rest of the link.

Lem [registers the family](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3003-L3031)
and [checks its type](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1278-L1364)
at revision `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`.
The following recipe covers ordinary rank-one schemes.

## Start at the declaration

1. Use `Family.adapter t D` to schedule and check selected families. With
   a standard plan `p`, use `p.adapter.combine (Family.adapter t p.types) rfl`
   and pass its hooks to `linkFilesWith`. Earlier specialized adapters
   retain precedence. The new adapter publishes no names, installs no
   operations and changes no pattern resolver.
2. For `a ∈ CrossTarget.Scheduled.sites b.files`, `Family.scheduled`
   gives input membership and target activity. Inspect `a.decl.span`.
   `Family.checkSite t a` checks the preceding lookup and visible namespace
   even if another adapter made the job. Its result `q` includes the original
   declaration, resolved type, source-ordered keys, original schemes and
   typed instances. `q.family` returns the ordinary directive metadata.
3. Choose an ordinary type substitution `σ` and result `r`. Use
   `f := a.through.hom` to move terms to the final signature.
   `Operation.lookup_after` preserves each resolved symbol under its
   qualified key. A later opening or local binding cannot redirect this use.

The checker strips constructor arrows **before** specialization. All
quantified constructor parameters must occur in the result. The case
function takes the subject first, then one callback per constructor in
declaration order. Each callback takes the original fields in order and
returns a fresh result parameter absent from the subject. A nullary
callback is a value. An inexhaustive declaration adds a final value of
the result type. The checker verifies the complete specialized arrow
type as well as the original widths. In particular, specializing the
result to a function does not increase a callback's field count.

The checker rejects duplicate keys, length formals, visible qualification
tags, written dictionary and range constraints, and ambiguous tuple
groupings. It needs ordinary typed symbols in the preceding lookup.
It checks one selected declaration. It does not implement Lem's priority
between competing families, resolve hidden dictionaries, validate inactive
declarations, or infer foreign type classes from `target_sorts`.

## What the equations establish

At a permitted type assignment `δ`, a payload is a constructor index
and its tuple of fields. `q.make` applies the actual constructor to
those fields. `Layout.Result` matches the subject against the images
of the constructors and uses the corresponding callback. It uses the
default only outside their union and only for an inexhaustive family.
This relation does not consult the case function.

| Law | Meaning |
| --- | --- |
| `Layout.separates_iff` | Unique results for every Boolean observation are equivalent to injectivity of the combined constructor map and coverage when promised. |
| `Layout.computes_iff` | Given separation, constructor and guarded default equations are necessary and sufficient for an installed case function to implement the relation. |
| `Checked.hit_iff`, `hits_iff` | One open equation per member quantifies over all fields, callbacks and defaults. The first theorem fixes an assignment. The second characterizes satisfaction of the entire emitted list. |
| `Checked.realizes_iff` | Once the Boolean rows hold, the remaining requirements at result type `r` are its own rows, promised coverage and the default on misses. |
| `Checked.case_iff`, `target_iff` | The actual open call equals a candidate exactly when the candidate is a relational result. Its branches and default can refer to later definitions. |

Boolean callbacks can distinguish any two different payloads, even
within the same constructor. Hence Boolean rows already force injectivity
and disjointness. They cannot exclude an uncovered value or make the
case function use the right default there. For a declaration without an
eliminator `Checked.Realizes` retains the constructor and coverage laws.
No case operation or equations are invented.

Use `q.hits σ has f r E.emit` with the [equation compiler](lem-link-equations.md)
for internal HOL, HOL4 or Isabelle/HOL. These rows are additional
obligations. The ordinary definition compiler does not add them as axioms.
For every selected site, `Standard.Denotation.site_cut` gives a prefix
and the actual suffix. For a model-expansive compiler, `E.site_iff`
reduces a condition on the site's reduct in **all** solutions with
permitted primitive inputs to the same condition on the admitted
prefix models that can finish the suffix. For designated primitive
inputs `E.runtime_iff` and `Development.runtime_reduct` identify the
site's precise table.

For sorted instances, apply `hit_iff` and `case_iff` only where the
sort conditions hold. A restricted proof cannot discharge the
unrestricted rows in `hits_iff` or `target_iff`. Those sentences range
over every assignment to all parameters, including phantom ones.

## Account for every family in a linked batch

Import [`Family.Whole.Thms`](../../../Silmaril/Logic/Lem/Directives/Family/Whole/Thms.lean)
for [whole-source reconstruction](lem-coverage.md#typing-every-selected-source-site).
The selected directive is an installation job. It names existing symbols
and has **zero expression operands**.

1. `adapter_iff` identifies exactly the successful returns of the family
   component, even under a combined policy. By `covered_iff`, require
   the original header check at the preceding lookup and scope, an empty
   publication, and the identity extension. `installation` builds the
   empty operand plan and `certificate` recovers the checked symbols.
   By `bijective`, the step gives each admitted preceding interpretation
   exactly one extension under any primitive policy.
2. Prove `law t i` for each installation `i`. This requires
   `(certificate i).Uniform` at the preceding runtime for **every**
   ordinary substitution, pointed assignment and result type.
   `Checked.obligations_iff` gives the equivalent test in a target
   reduct. Besides the constructor rows it retains coverage when
   promised, the default on misses, and injectivity when there is
   no eliminator.
3. For a build with `w.rules = some (Family.rules t)`, use
   `ready_iff` and `Reconstruction.Whole.build_ready_iff` to construct
   a matching tree of the original files. With a model-expansive
   equation compiler, `batch_iff` equates existence of that tree with
   existence of one target model solving the definitions and all family
   obligations with the designated primitive table. `goals_iff` then
   identifies truth of all emitted goals in **any** such solution with
   truth of the original claim trees over all their parameters and locals.
   Proving the claims is a separate step.

In a mixed development use `Reconstruction.Whole.Contract.union` for
different kinds of jobs. `law_iff` works at an individual family site.
`joint_iff` works with arbitrary other jobs but requires this contract
for every scheduled `pattern_match`. The specialized String, Transform
and Set adapters publish a registration marker and need their own
contracts. A solver for the generic declaration does not certify those
publications or the lowering of pattern expressions.

If the primitive inputs can vary, use `inputs_iff` with **one** table
`I`, including its type carriers. Existence of an admitted target
expansion realizing all scheduled families is equivalent to permission
for `I` and all their laws in the respective reducts of
`Standard.VerifiedTargets.restore b.files.extension I`. For a single
site and a given preceding interpretation, `site_expansion_iff`
requires reachability and realization there. `site_iff` tests all
reachable interpretations and by itself gives no existence guarantee.

## Using a member in a pattern

`Checked.tag_iff` recognizes the member's image. `select_hit` returns
the original packed fields there. `constant` handles a nullary member.
`constructor` builds an ordinary `Pattern.Constructor` of the original
arity using standard product operations and `Datatype.Payload.type`.
Supply realization at Boolean and payload result types, and a typed
fallback for selection on failure. The standard packing laws follow
from `Fields.pack_value`, `build_value` and `Payload.encode_decode`.
A custom `view` needs a surjective packing operation and a builder
agreeing with the constructor on packed fields. The existing
[pattern resolver](lem-patterns.md) still has to select this view and
justify nested patterns, clause order and any totality claim.

## Examples and stock output

The [two-file regression](../../../Silmaril/Logic/Lem/Directives/Family/Tests.lean)
imports `Flags.active = true` and a polymorphic conditional `Flags.split`.
The client declares the singleton family, then defines its own
`active = false`. The claim uses the default. The proof checks the
located declaration and the exact checked claim, and exhibits one model
of all definitions, case rows at every result type, and the claim for
each of the three mathematical compilers. An operation that always
chooses the first branch passes its constructor equations and fails
the default law.

The [whole-source regression](../../../Silmaril/Logic/Lem/Directives/Family/Whole/Tests.lean)
uses those same files and proves the original goal in a matching tree.
Changing only the imported conditional and recomputing the definitions
yields a solution of all defining and constructor equations that fails
on a miss. A separate exhaustive singleton declaration over `bool`
type-checks but cannot cover both Boolean values in **any** model.

The [nominal regression](../../../Silmaril/Logic/Lem/Directives/Family/NominalTests.lean)
checks the original polymorphic tree declaration and its nullary and
two-field members under both standard profiles. This is a typing test.
In the pinned compiler, `lem -hol -isa tree.lem` rewrites the defining
match of `casesOf` to `casesOf x leaf (fun y b -> node y b)`.
Isabelle2026 rejects the extra variable on the right. HOL4 at
[`b92a6db`](https://github.com/HOL-Theorem-Prover/HOL/commit/b92a6db59ff2b41870fb3481adec0323bdb8803f)
cannot prove termination of the call with eta-equivalent arguments.
Removing the optional eliminator from **this declaration** yields
definitions accepted by both provers. A source family certificate
gives no general assurance for the printer or its choice of a case
function. Use [native readback](lem-emitted.md) for artifact claims.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Directives.Family.Whole.Tests +Silmaril.Logic.Lem.Directives.Family.NominalTests"
```
