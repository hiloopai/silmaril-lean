# Class-qualified Lem inductive relations

```lem
class (C 'a) val pick : 'a -> bool end
indreln [R : forall 'a. C 'a => 'a -> bool]
  intro : forall x. pick x ==> R x
```

At each carrier and dictionary for `C`, the least predicate `R`
is exactly that dictionary's `pick`. The rule forces inclusion
wherever `pick` is true. The method itself is closed under the rule,
so leastness gives the reverse inclusion. At the Boolean carrier,
identity and negation give different answers on **both** inputs.

## Source and pin

The [pinned manual][manual] puts a type scheme in each relation header
(§7.6) and permits a list of class predicates in a scheme (§7.8).
Classes and instances supply methods (§§7.15–16, 9). [Imports][imports]
and [backend linking][backend] are separate (§§6, 8). The example
needs no library import, instance or target representation.

Both pinned selections accept the text above in `rel.lem` and print
`val R : (Rel.C 'a) => 'a -> bool`. The [checker][checker] reads the
prefix and puts the plain predicate types in the recursive environment.
It [exports][export] constraints obtained by checking the group.
These can differ from the written list.

**The emitted relation has no dictionary argument.** HOL4 uses
`dict_Rel_C_a.pick_method x` in the premise and `R x` in the head.
Isabelle uses `(pick_method dict_Rel_C_a) x` and `R x`. In both outputs
an imported `let call x = Rel.R x` takes a dictionary and ignores it.
The [kernel example][tests] proves that no single dictionary-independent
Boolean predicate can implement the two methods above. The comparisons
below concern dictionary-taking definitions in the repository's target
models. Acceptance and emission give no native adequacy guarantee.

## Link the written scheme

Import `Silmaril.Logic.Lem.Indreln.Source.Qualified.Read`. Given a
certified parse `files` and its `Standard.prepare t files.val` result
`p`, use the [opt-in hooks][standard] with the existing linker.

```lean
let r := Indreln.Source.Qualified.rules p
let h := Indreln.Source.Qualified.over p (Indreln.Source.Qualified.checked t)
Elaboration.linkFilesWith r p.types h files.val
```

The underlying policy is `Numeric.Class.policy p`. The ordinary
Standard policy still declines the probe. The [ordinary test][tests]
combines the qualified Whole reader with the class declaration reader.
It matches every applicable site of the defining file and a module
re-export. `Shallow.family?` finds `Client.Export.R` at its full profile.
Separate links prove the imported wrapper forwards its dictionary for
every assignment and that a local Boolean instance gives the expected
ground results. The latter link extends the pin's accepted uses.

## What is checked

* [Headers][headers] require shared type and length parameters, ranges
  and ordered nonempty class requirements. Members may have different
  plain arguments. `constraints` certifies each written predicate against
  the preceding scope. `admits_iff` recovers the written ranges.
  `specializes` identifies the dictionary arrows followed by the member's
  predicate type. Installation needs a witness for the common range domain.
* [Method operands][methods] use the preceding class inventory,
  selected dictionary evidence and numeric family signatures. Symbolic
  forwarding checks class identity, parameter substitution and lexical
  slot. Equal erased types do not justify exchanging dictionaries. The
  [mutual test][mutual] checks two classes with identical dictionary
  carriers, the order of both methods in the original premise and both
  recursive premises in a cycle.
* The [open judgment][open] checks the entire premise and every head
  argument. In each clause the environment is
  `extend (extend (characteristic X) ds) ρ`. Candidates `X` vary
  together, dictionaries `ds` stay fixed, and locals `ρ` range
  independently for each rule. [Compilation][compile] abstracts the
  inputs outside the intersection of closed families.
* [Family.leastAt][laws] requires the preceding data and list laws and
  monotonicity of the **whole** consequence operator at the selected
  length, type and dictionary assignment. This includes effects on
  head arguments. The source specification uses the original typed
  trees. `specifies_iff` identifies the unique table when monotonicity
  holds everywhere. There is no continuity or finite convergence
  assumption. The quantification covers every well-typed dictionary,
  including any satisfying further class laws. Selection alone proves
  no algebraic law for a method.
* [Batch][batch] checks selection, publication and vacancy, installs
  the compiled table and records the qualified signatures.
  [Evidence.tree_at][whole] preserves exact Whole operand positions
  and trees at every size. `Evidence.linked` tracks exported symbols
  and their runtime along a suffix. `site_admitted` gives the table
  and source law in every admitted final model with pinned
  installations. `Batch.generic_least` needs the data and list laws
  and pointwise monotonicity again on changed carriers.
* [Family.hol4 and isabelle_at][targets] compare the predicate at the
  same dictionaries in the induced models. They need monotonicity
  only at that assignment. Under full admission, `hol_eval_iff`
  expands the quantifiers in sorted HOL, `hol4_equation` allows any
  expansion of the designated parent satisfying the fresh equation,
  and `isabelle` decodes the entire extended table.

## Automatic coverage

The [direct reader][read] handles groups without length parameters.
It proposes binder types from annotations or the corresponding head
positions, then rechecks the emitted terms against the original trees.
The [monotonicity check][direct] permits direct candidate calls on
candidate-independent arguments with stable heads. It declines uses
such as passing a candidate to an arbitrary higher-order operation.

The [symbolic reader][unary] handles one rule forwarding one dictionary
to a visible unary method or qualified family. It checks the binder,
both occurrences, the target, the symbolic substitution and the
dictionary type. The [length example][width] proves the imported
predicate equals the method for **every** natural vector length,
including zero. No ground length instance is needed.

More general families need original typed groups for every admitted
size, with the same checked source forms, and a monotonicity proof.
`Family.fromReader_exact` identifies the checked proposals throughout
that domain. The range witness search and both readers are incomplete.
The policy requires explicit shared constraints and excludes generated
functions and witnesses, inline requirements, and recursion that changes
instantiation or dictionary. Installation uses noncomputable full
predicate quantification.

## Reproduce the checks

```sh
m=Silmaril.Logic.Lem.Indreln.Source.Qualified
lake build --wfail +$m.Tests +$m.MutualTests +$m.Unary.Tests
for test in Tests MutualTests Unary.Tests
do
  lake env leanchecker --fresh "$m.$test"
done
```

Save the named literals from the three test modules in separate
directories per trial. Run `lem -hol -print_env` and
`lem -isa -print_env` with the defining file followed by the client
if present. The pin is `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`.

| Trial | Both pinned selections |
|---|---|
| Exact text above, alone or with the re-export or forwarding client | Accept. The premise reads the method and the head omits the dictionary. |
| Length class with re-export, or two mutually recursive predicates | Accept. The emitted heads also omit the dictionaries. |
| Boolean instance with `R true` and `R false` | Reject the first call with a mismatch between `bool` and `'a`. |
| Change `class` to `class inline` | Reject the explicit constraint. |
| Replace `pick x` by `true` | Accept and drop the unused constraint in the printed environment. |
| Omit `C 'a =>` | Accept and infer `C` in the printed environment. |
| `wrong.lem` with `Other` in the header | Accept and print `C`. The opt-in checker declines. |
| `negative.lem` with `if R x then false else pick x` | Emit both theories. The opt-in checker declines. |

For the exact probe with a trailing LF the SHA-256 digests are

| File | SHA-256 |
|---|---|
| `rel.lem` | `d3ea19e55051f906e0bf14c2cef37eb4a2a6bedc8f662cf53635b4f9b0b50e1f` |
| `relScript.sml` | `e136aec2468584024577a382fd3970838d3051128e089211919f990e914aca40` |
| `Rel.thy` | `828b2fe5b0aae75f7561f17d77cc3e8e0efb0fcbe58842054165b5f24fb9cb55` |

[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#inductive-relation-definitions
[imports]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#importing-modules
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/backend_linking.md
[checker]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1871-L1968
[export]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3150-L3162
[open]: ../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Defs.lean
[compile]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Compile/Inputs.lean
[direct]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Direct/Thms.lean
[standard]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Standard.lean
[headers]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Headers.lean
[methods]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Methods.lean
[laws]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Thms.lean
[batch]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Batch.lean
[whole]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Whole.lean
[targets]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Targets.lean
[read]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Read.lean
[unary]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Unary/Read.lean
[tests]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Tests.lean
[mutual]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/MutualTests.lean
[width]: ../../../Silmaril/Logic/Lem/Indreln/Source/Qualified/Unary/Tests.lean
