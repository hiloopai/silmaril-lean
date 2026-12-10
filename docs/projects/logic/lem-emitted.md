# Checking an emitted Lem definition or assertion

Use [`Standard.VerifiedTargets.Emitted.Thms`][api] when checking an actual
output of the [standard linker](lem-standard.md) and the pinned Lem compiler.
The unit of verification is a **closed monomorphic definition RHS or
assertion after native elaboration**. The two native readers extract kernel
terms from the generated theories. Lean checks their complete structure
against the selected source and interprets them using the
[existing native target proofs](lem-verified-targets.md).

## What changed when we swapped two arguments?

The [example][fixture] links a client and lines 14 and 34–40 of
[`library/list.lem`][list]. Padding in the projected file preserves the
original positions of those lines. The rest of the library, including its
dependency imports, is omitted. The client defines
`addbits = fun a b xs -> a :: (b :: xs)` on Boolean lists. It also
defines `keepbit = fun x y -> x` and asserts `keepbit true false`.

| Profile | Selected foreign job for `List.::` | Definition in the native kernel | Constructor |
| --- | --- | --- | --- |
| HOL4 | `::`, line 37, bytes [1488, 1542) | `client$addbits_h` | `list$CONS` |
| Isabelle/HOL | `#`, line 39, bytes [1598, 1651) | `Client.addbits_i` | `List.list.Cons` |

[`Lists.located` and `occurrence`][source] check both original lexical
sites, including the columns and zero-based declaration indices in the
projected block. [`Build.install_site`][site] connects the saved block and
its remaining suffix to an input file. The replay compares the selected
bytes and offsets to the upstream checkout.

| Input to the stock prover | HOL4 | Isabelle/HOL |
| --- | --- | --- |
| Original infix client | Accepts. Lean validates both definitions and the claim. | Same. |
| Reverse just the two heads in the emitted file | Well typed. Lean rejects it. | Same. |
| Write `List.cons a (List.cons b xs)` in the client | The emitted prefix `(::)` is free in this theory. Definition rejected. | Prefix `(#)` resolves to the original term. |

Both kernels prove the result on `true`, `false` and the empty tail.
Swapping the heads changes the result to `[false, true]` while keeping
every name and type. Lean's `swap_rejected` checks that the altered
readback passes the type checker and fails source comparison.
The prefix replay compares the alternative output against the original
infix certificate. The Lean source theorem concerns the infix client.

## How to check another expression

1. Link for the selected target. Use `Subject.definition` with a public
   value at the declared scheme and a definition job for its canonical
   key, or `Subject.claim` with a successful named lookup. The header
   uses [`Output.ofBuild`][output] on the final build. It checks the
   target, definition versus claim, theory and name. This profile uses
   flat paths, ordinary renames and the auxiliary theory for assertions.
2. Extract the resolved kernel term. The [HOL4][holml] and [Isabelle][isaml]
   examples walk typed terms and reject free or schematic variables.
   After the header, write the type and expression in prefix order.
   Type tags are `bool`, `nat`, `list`, `prod` and `arr`. Expression
   tags are `true`, `false`, `bound i`, `const theory name type`,
   `abs type body` and `app function argument`. Binder zero is
   innermost. Qualified operators determine the type tags.
3. Supply one table entry for each needed qualified constant at each
   result monotype, including its full source type substitution.
   [`Subject.decode`][reader] reads the fields independently of the
   expected expression. `Core.Linked.check` checks application domains
   and the whole result type. Missing or ambiguous entries, out-of-scope
   binders, a different header and trailing fields fail.
4. [`validate`][check] compares the result with the unfolded source.
   Choose which earlier equations to retain, typically starting with
   `retainSites d.foreignSites`. A definition cannot retain itself.
   Use `b.files.extension.trackKeys` or another certified reverse lookup.
   Missing canonical identities fail. Equality checks all type arguments.
   HOL4 uses `hol4Table` and `Mapping.forget`. Isabelle uses the
   source vocabulary and the identity map.
5. Use the returned `Checked` certificate. `decoded` records successful
   reading, `unique` rules out a second result and `fields` reconstructs
   the exact header, type and ordered body fields. `source` gives typed
   structural equality after erasing route evidence. Supply the primitive
   equations for that expression in the chosen native model.

## What the kernel proves

The semantic results hold in **any admitted source model**. For the
pinned runtime use `Development.adaptedModel b`.

- `Checked.hol4` compares the native denotation with the source value
  under standard pointed carriers and `Mapping.Compatible`.
  `compatible_iff` limits the checks to actual occurrences.
  `hol4_local_iff` handles a later use of a monomorphic definition.
  The source key and emitted theory/constant must match. Given agreement
  on the earlier body, the defining equation in the same target model
  is equivalent to agreement at the later occurrence.
- `Checked.isabelle` compares the decoded HOL term with the encoded
  source value. `isabelle_claim` gives an iff for Pure validity in a
  model of the HOL judgment rules. `ofImports` builds the required
  representation from ground carrier bijections, a single operation
  per qualified name and type, and checks linking its value to each
  target slot. Use `VerifiedTargets.slot_iff` for deep slot equations.

In the [HOL4 example][hol], the only imported operation for the list
function is Boolean `CONS`. An equation with the decoded `keepbit` RHS
discharges the entire claim. With the two declared schemes and separated
type names, `hol4_model` supplies a joint model. The [Isabelle example][isa]
independently interprets the two used schemes by list construction and
first projection. It checks the projection against the earlier RHS.
Both list theorems apply to all heads and tails. No assertion is installed
as a source axiom.

## Reproduction and trust boundary

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Standard +Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Audits +Silmaril.Logic.Lem.Directives.Linker.Output.Tests'
python3 tests/lem/emitted.py --hol4 /path/to/HOL --isabelle
```

The first command needs only the repository toolchain. The
[optional replay][run] builds [Lem][list] using OCaml, ocamlbuild and
ocamlfind, checks the [HOL4 revision][holpin] and [Isabelle2026][isapin]
on `PATH`, and prints SHA-256 hashes of the generated files. Each flag
can be used separately. An optional positional argument specifies a local
Lem repository from which to fetch the same pin.

The replay loads the emitted definitions and checks the resulting
theorems. HOL4 replaces the auxiliary testing helper with a kernel proof
of the unchanged assertion quotation. Isabelle's generated proof of
`keep` uses the normalization oracle here. The replay independently
reproves the stored proposition by simplification, checks the conclusion
and audits the new proof for oracles and hypotheses. The original
Isabelle theories are unchanged.

The Lean theorem begins at the fields. Native parsing, kernel access,
the ML readers and the external byte comparison are outside that proof.
A fabricated readback alone gives no evidence about a file. The replay
checks the actual readback against the kernel-checked fields and runs
the validator on it. Use the replay only on trusted scripts, since native
theories can execute ML. This check covers individual observations.
It does not establish correctness of Lem's printer, arbitrary imported
theories or all output declarations. Schematic types, custom type
operators, free arguments on definition left sides, unsupported syntax
and changes of term shape during elaboration need further rules.

[api]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Thms.lean
[reader]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Defs.lean
[check]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Check.lean
[output]: ../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean
[site]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[fixture]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Defs.lean
[source]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Source.lean
[hol]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Thms.lean
[isa]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Lists/Isabelle.lean
[holml]: ../../../tests/lem/emitted/observe.sml
[isaml]: ../../../tests/lem/emitted/Observe.thy
[run]: ../../../tests/lem/emitted.py
[list]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L14-L40
[holpin]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
[isapin]: https://isabelle.in.tum.de/repos/isabelle/rev/096842708b28
