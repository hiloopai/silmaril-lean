# Prove a selected parser implements a grammar

Use [`Bundle.Valid`][bundle] to certify a family of existing typed Hoare
sentences. Each key can have its own input and output indices, precondition,
postcondition and partial or total correctness policy. The same class can
certify the functions in a parser library and the meaning of their specs.
The only shared argument between these two proofs is the family of specs.

## Run two calls

Save this as `Client.lean`. The first call consumes nine bytes and returns
7. The second reads the remainder and returns 0. Requiring the *original*
input to contain exactly one statement fails.

```lean
module

import Silmaril.Machine.SQLite.SelectDigit.Linked.Thms
meta import Silmaril.Machine.SQLite.SelectDigit.Linked.Defs

open Silmaril.Logic.Hoare Silmaril.Formats.Grammar.Prefix
open Silmaril.Machine.SQLite.SelectDigit

example : Bundle.Valid (Contract.entries (code digit) (fun k => Spec.ofPrefix (grammar k))) :=
  Contract.grammar spec

example : Bundle.Valid (Linked.goals Linked.linked digit) := inferInstance

example (bs : List UInt8) (n : Nat) :
    Contract.whole (statement digit) bs = some n ↔ statementGrammar n bs :=
  read_iff bs n

#print axioms Linked.linked_iff
#print axioms Linked.framed
#print axioms read_iff

public def main : IO Unit := do
  let input := "SELECT 7;SELECT 0;".toUTF8.data.toList
  let some parse := Linked.lookup Linked.linked digit (Linked.slot .statement)
    | throw (IO.userError "unresolved statement")
  let some first := observe parse input
    | throw (IO.userError "bad first statement")
  IO.println (first.value, first.stop)
  IO.println (repr (Contract.whole parse first.rest))
  IO.println (repr (Contract.whole parse input))
```

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Hoare.Bundle.Examples +Silmaril.Machine.SQLite.SelectDigit.Examples"
lake env lean -DautoImplicit=false -DwarningAsError=true --run Client.lean
lake env leanchecker --fresh Silmaril.Logic.Hoare.Bundle.Examples
lake env leanchecker --fresh Silmaril.Machine.SQLite.SelectDigit.Examples
```

The [machine client][checks] checks the two interfaces, both range boundaries,
truncation, trailing input, a missing slot, a missing import and an always
rejecting provider. The [function client][functions] uses the existing
one-function register machine, two selected entries in one image with a
looping neighbor, and aliases of those entries.

## Choose what a call promises

[`Contract`][contract] uses the existing ordered
[`Grammar.Prefix`][prefix] parser and its independent success relation
`Spec α`. The input and remainder are lists of bytes. The semantic value
has type `α`. The negative result is positionless.

| Postcondition | Obligation for input `i` and reply `r` |
| --- | --- |
| `sound P` | Each `r = some (a, rest)` implies `P i a rest`. An always rejecting function qualifies. |
| `complete P` | Each `P i a rest` implies `r = some (a, rest)`. This requires agreement on both the value and the remainder if there are multiple derivations. |
| `agrees P` | Both directions. By `rejection_iff`, `none` means there is no allowed pair. |

Use [`total_iff_models`][rules] for one pure function or `valid_iff_models`
for a family. Total correctness excludes traps and nonprogress. It permits
an ordinary return of `none`. Completeness is a separate property of the
postcondition.

A semantic grammar `G : Tokenization.Family α` relates a value to its
consumed word. `Spec.ofPrefix G` requires the input to equal that word
followed by the remainder. For a procedural spec `P`, forward inclusion
`P ≤ Spec.ofPrefix G` transfers soundness and reverse inclusion transfers
completeness. Use `grammar_sound` or `grammar_complete` when only one
direction is available.

For both directions, prove `Bundle.Valid (Contract.specEntries specs gs)`
with `valid_specs_iff`. Here a spec is a function returning a predicate on
value/remainder pairs. Its equality to the grammar predicate is logical and
requires no executable grammar oracle. `Contract.grammar specs` composes
the two certificates. `observe_grammar` identifies the exact word and its
length at a reported stop. `whole_iff` characterizes the reader that
requires an empty remainder. Generic grammars may admit the empty word.
See the [parser conventions](../conventions/parsers.md) for other failure
and ambiguity policies.

## Select and link functions

Use the [bundle rules][transport] with the existing
[implementation API](hoare-implementations.md).

1. `Bundle.calls` forms total judgments over plain code. Use a singleton
   key for one function, or the member subtype of a bag for all its bodies.
   `Valid.get` extracts one judgment. `rekey` permits aliases and restrictions.
   Keys outside the interface have no certificate.
2. `Valid.conseq` checks that requested inputs are admitted and provider
   guarantees entail caller requirements. `Valid.resolve` requires actual
   lookup of the specified bodies. `lookup_total_iff` detects missing keys
   when at least one input is admitted. Its logic uses `Selection.plain`
   and `optional`, where missing code traps.
3. For code with an independent execution semantics, use `Valid.map` with
   a proved refinement, or `Valid.framed` with per-key simulations and
   frame-preserving decodings. The latter requires input coverage, return
   decoding, and reflection of faults and nonprogress. The source frame
   must already hold. `carry_total_iff` handles the special case of an
   evaluator that explicitly carries a saved component around each call.

The [example bag][link] has two owners and one import. Its link witness
checks the designated target, symbol, interface and effect bounds. Its
placement policy has no addresses. The caller passes the remaining input
to the provider and resumes at the returned suffix. [`linked_iff`][linked]
proves that the linked pair meets the grammar contract exactly when the
digit provider meets its procedural spec. The reverse implication uses
the public digit export. `unlinked_invalid` excludes an unresolved caller.
`framed` proves endpoint equality for an arbitrary saved component.

An adapter for a relocatable object would still have to justify extraction,
symbol resolution, placement, relocations, the calling convention and the
execution model, including all faults and nonprogress. The example makes
no claim about binary files, loaders, transient writes or concurrent
interference. For the relevant file concepts see the
[ELF gABI](https://gabi.xinuos.com/elf/).

## Exact language and provenance

The [statement grammar][language] admits only uppercase `SELECT`, a single
ASCII space, one ASCII decimal digit and a semicolon. The result is the
natural number denoted by the digit. The prefix API also returns all
trailing bytes untouched. The independently callable digit consumes one
byte. There is no token normalization, database execution or equivalence
claim about SQLite's parser or SQL in general.

The original scalar action uses **Neel Krishnaswami**'s typed λ_iter
([attribution][notice]) through [SimpleProfiles][ssa]. The
[`decode_eq` theorem][client] proves that its 8-bit subtraction agrees
with natural subtraction under the lower-bound check. The upper bound
restricts the grammar to decimal digits. The rest of the parser runs in Lean.

Public references for this subset are SQLite's
[SELECT](https://www.sqlite.org/lang_select.html) and
[literal values](https://www.sqlite.org/lang_expr.html#literal_values_constants_),
and [RFC 20](https://www.rfc-editor.org/rfc/rfc20) for ASCII.

[bundle]: ../../Silmaril/Logic/Hoare/Bundle/Defs.lean
[transport]: ../../Silmaril/Logic/Hoare/Bundle/Thms.lean
[functions]: ../../Silmaril/Logic/Hoare/Bundle/Examples.lean
[prefix]: ../../Silmaril/Formats/Grammar/Prefix/Thms.lean
[contract]: ../../Silmaril/Formats/Grammar/Prefix/Contract/Defs.lean
[rules]: ../../Silmaril/Formats/Grammar/Prefix/Contract/Thms.lean
[language]: ../../Silmaril/Machine/SQLite/SelectDigit/Defs.lean
[client]: ../../Silmaril/Machine/SQLite/SelectDigit/Thms.lean
[checks]: ../../Silmaril/Machine/SQLite/SelectDigit/Examples.lean
[link]: ../../Silmaril/Machine/SQLite/SelectDigit/Linked/Defs.lean
[linked]: ../../Silmaril/Machine/SQLite/SelectDigit/Linked/Thms.lean
[ssa]: ../../Silmaril/SSA/SimpleProfiles/Syntax.lean
[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
