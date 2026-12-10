# Checking both Lem prover selections

A Lem name can have one type and two different meanings. Use
[`CrossTarget.linkSources`][defs] to check one original batch with both the
HOL4 and Isabelle/HOL selections. Use `Standard.Linked.named_targets` when
the question is how **one** selection translates into both prover rooms.
[Standard][standard] remains the parser and linker for both uses.

## What §6.2.2 requires

The [manual][manual] asks for a preceding `val` and a definition for each
backend **on which the name is used**. HTML and LaTeX can display source
without such an implementation. In the [pinned typechecker][specs] the
error for a fresh target-specific name lacking a `val` is commented out.
Subsequent bodies are checked against the existing type, class constraints
and length constraints. The implementation [extends the same constant][extend]
by taking the union of its target sets. There is no equality check on the
ordinary right-hand sides.

Two different sets matter.

- **Overlap** uses the declared targets, including unrequested backends.
  A later ordinary definition must add new targets. An inline can refine
  an ordinary definition. An unrestricted inline is overridable, while
  a target-specific inline [locks its slots][lock].
- **Availability** uses the [effective backends][effective] of the current
  declaration. A [use][use] checks the difference between that set and
  the constant's targets *so far*. A later body cannot repair an earlier
  use. Even when the effective set is empty, Lem [checks the declaration][walk].

The implicit set and its complements exclude the explicit Lem translation
target. Rename lists, ASCII spellings and typesetting have distinct
[directive rules](lem-directives.md). A printer label alone gives no new
source binding.

## Run a joint check

```lean
module
import Silmaril.Logic.Lem.CrossTarget.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Defs

open Silmaril.Logic.Lem.CrossTarget

def files := [("branch.lem", "
  val flag : bool
  let {hol} flag = true
  let ~{hol} flag = false
  assert probe : flag")]

#guard match linkSources files true with
  | .error _ => false
  | .ok d =>
    (d.require ["Branch", "flag"]).isOk &&
    observations d.hol == [(["Branch", "probe"], true)] &&
    observations d.isa == [(["Branch", "probe"], false)]
```

Pass `true` to require a preceding specification for every tagged ordinary
binding. The default permits inferred signatures as in the pinned checker.
Supply the whole import closure as filename/text pairs. To reuse two
prepared or resumed developments of that same batch, call `compare h i`.
Linker diagnostics retain their target and source span. Joint errors identify
overlap, unexamined ordinary bodies, incompatible profiles, ambiguous tuple
arities or inconsistent scopes. `d.require` additionally demands that a
specific public spelling be available on both selections.

## Guarantees on success

The [proof API][thms] separates four questions.

| Question | Evidence |
| --- | --- |
| Which source was checked? | `runs` recovers the two Standard successes on the unchanged batch. `inputs_eq` identifies their parses. `declarations_iff` identifies the lexical walk with `InSources`. Both chains retain their own typed jobs and dependency orders. |
| Which definition has this name? | `specAlias`, `jobAlias` and `publication` identify canonical owners from source specifications and actual publications. `Audit.exclusive` gives unique active ordinary keys for **every** target. A recursive group counts once per function. `covered` gives at least one checked selection for each plain let. |
| What does a shared spelling resolve to? | `resolves_iff` and `symbols_eq` apply to the public scopes and pairs of jobs at the same file and offsets. `claimed` recovers both occurrences of a selected claim with its body, label, kind and matching frozen scopes. `installed_iff` characterizes adapter-only installations by source occurrence and activity. `inactive_iff` characterizes the declarations inactive on both targets. |
| Do the types agree? | `aligned` gives the same installed profile for selected plain alternatives of one owner. `definitions` recovers both lowerings and denotations for ordinary definition jobs. `require_iff` characterizes successful joint lookup exactly. `shallow` returns existing typed shallow values. `Shared.family` retains both arities, the full symbolic body and all ranges. |

[Source identities][identity] come from the declaring module, including
enclosing modules. Opens and includes can shadow a public name without
changing an earlier definition's owner. A `val` ASCII name or forward
alias can discharge its primary. An inline through that alias can conflict
with a later ordinary definition through the primary even on OCaml alone.
[Scope comparison][scope] respects leftmost value lookup and module
prefixes. It checks type heads, type bindings and constructor tags. It
allows different printer metadata and different scopes at different jobs.

## When meanings agree

[`Examples.flag`, `different` and `stable`][example] replay the named file
in the kernel. The checked Boolean flag at the same key denotes true on
HOL4 and false on Isabelle/HOL. The first assertion therefore has different
validity in the two pinned rooms. A second assertion, `if flag then true
else true`, holds in both. `Linked.named` transfers each observation
through the institution of its **own** selection.

For a common fragment, give scheme-preserving maps into the two final
worlds, a shared carrier interpretation, and pointwise equality on the
mapped primitives at every type assignment. `dependencies`, `toHOL` and
`toIsa` build such maps from a chosen set of canonical typed keys.
`eval_agree` handles arbitrary terms and environments. `saved_agree` and
`run_agree` require the two saved bodies or claim terms to be images of
one typed term. Equal source text alone cannot supply that fact.

`Linked.entails_agree` proves an iff for arbitrary sets of translated
premises and a translated conclusion from the common fragment. The proof
identifies the two runtime reducts, uses the [inhabited pinned model
classes][development] and applies the existing model-expansive target
translations. Other symbols can differ. The result concerns translated
sentences in those rooms and does not identify the full prover institutions
or validate emitted scripts.

## Limits and checks

- The [inventory][inventory] covers named ordinary, recursive and inline
  lets in files and nested modules. Destructuring top-level bindings are
  outside this profile. The linker handles transformations, class members,
  relation groups and directives. The joint checker compares advertised
  canonical values and families from their jobs. It does not recheck every
  unselected declaration or every backend representation. Inspect
  `d.inactive` and each selection's `foreignSites` separately.
- An ordinary body outside both requested targets is rejected, even if it
  is well typed. An unselected inline may remain when the name has an
  installed profile, as with [`Bool.imp`][bool]. Its inactive body has no
  lowering certificate. A target-private binding without a `val` can be
  used privately. Standard may reject an undischarged `val` that the
  reference permits when unused. Standard also requires a checked equation
  for an inline replacement of an existing value.
- [Profile equality][signatures] compares lowered schemes and numerical
  families. It does not invert erasure or reconstruct class constraints.
  The checker conservatively rejects right-nested products anywhere in
  shared tagged profiles because flat triples and nested pairs can erase
  alike. Scope checks can be stricter than necessary for unused names.
  The pairwise scans are intended for development-sized batches.
- The vector example checks different numeric family bodies in Standard.
  The pinned compiler reports an unimplemented numerical-variable feature
  during emission for this example. It is a Lean regression only.

```sh
lake build --wfail +Silmaril.Logic.Lem.CrossTarget.Audits +Silmaril.Logic.Lem.CrossTarget.Tests
python3 -B tests/lem/cross_target.py
```

The [differential runner][replay] builds the pinned compiler using the
[surface test prerequisites](lem-surface.md). Each case runs **one**
`-hol -isa` invocation. It checks the emitted flag definitions, the
expected reference diagnostics and the complete original `library/bool.lem`
with all 22 true claims in each linked runtime. [Lean regressions][tests]
include cases where both single-target runs succeed and the joint check
fails. The proof audit permits only the repository's three standard axioms.

[defs]: ../../../Silmaril/Logic/Lem/CrossTarget/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/CrossTarget/Thms.lean
[identity]: ../../../Silmaril/Logic/Lem/CrossTarget/Identity.lean
[scope]: ../../../Silmaril/Logic/Lem/CrossTarget/Scope.lean
[inventory]: ../../../Silmaril/Logic/Lem/CrossTarget/Source.lean
[signatures]: ../../../Silmaril/Logic/Lem/CrossTarget/Signature.lean
[example]: ../../../Silmaril/Logic/Lem/CrossTarget/Examples.lean
[tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Tests.lean
[replay]: ../../../tests/lem/cross_target.py
[standard]: lem-standard.md
[development]: lem-development.md
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#target-specific-definitions
[specs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1730-L1794
[extend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1984-L2016
[effective]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L121-L180
[use]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1205-L1227
[walk]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3503-L3515
[lock]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2449-L2461
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
