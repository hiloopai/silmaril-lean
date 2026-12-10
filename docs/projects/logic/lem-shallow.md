# Using linked Lem functions and assertions in Lean

[Shallow][defs] gives native Lean names to values and proof goals in a
[Lem development][linker]. The [worked example][examples] imports the
three-parameter [composition declarations][comb] verbatim, with a separate
client file. It proves one assertion in two ways and refutes another.
The imported excerpt is two complete declarations from `function.lem`.
The example does not load the rest of the upstream library.

## A first client

```lean
module

public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section
open Silmaril.Logic.Lem
open scoped Shallow

def files := lem_files% [
  "client.lem" => "import Flip assert twice : Flip.neg (Flip.neg true)",
  "flip.lem" => "let neg x = if x then false else true"]

def linked := lem_link% files
def ref := lem_export% linked.development ["Flip", "neg"] ⟨0, .arr .bool .bool⟩
def neg : Bool → Bool := lem_at% ref []
def twice := lem_claim% linked.development ["Client", "twice"]

theorem neg_eq (x : Bool) : neg x = (if x then false else true) := by lem_rfl
theorem body : twice.claim.run = neg (neg true) := by lem_rfl

theorem proved : twice.Holds := by
  rw [Shallow.NamedClaim.Holds, body, neg_eq, neg_eq]
  rfl
```

Keep `import all` in the file that certifies literals. It makes the
surface implementation available for proof checking. Consumers of the
resulting declarations can use ordinary imports. Expose definitions if
subsequent modules need to reduce them. Prove equations once and use
`rw` or `simp` on those equations in larger proofs.

## Selection and certificates

| [Scoped notation][notation] | Result |
| --- | --- |
| `lem_files% ["name.lem" => "text", …]` | A `Parsed` value indexed by the exact filename/text pairs, with proof of `parseSources`. |
| `lem_basic% files target` | A closed `SourceDevelopment` for the original `linkSources`. |
| `lem_link% files` | A `SourceDevelopmentWith` using HOL target selection, the unit type model and empty hooks. |
| `lem_link% files with rules types hooks` | The same API with explicit `Rules`, `Core.TypeModel` and matching `Hooks`. An `Adapter` supplies `.hooks`. |
| `lem_after% imports files hooks` | Continue from checked source imports under the same rules and carriers. The source index concatenates both batches. |
| `lem_export% b path scheme` | A `Value` with public resolution, canonical key and world lookup at exactly this scheme. |
| `lem_at% v [A, B, …]` | Apply the designated runtime to the symbol at these `HOL.Pointed` carriers, in parameter order. |
| `lem_claim% b key` | A `NamedClaim` with proof of lookup. Its `.Holds` is a separate proposition. |

Here `b` is the `.development` of either source linker. The public
resolver handles module and value aliases. Each path component is a string,
so `["Client", "F.comb"]` and `["Client", "F", "comb"]` are distinct.
Claims use canonical labels and preserve the kind, source spans, scope
and checked body. Inspect `.claim.kind` to distinguish an assertion,
lemma or theorem. Target selection can remove a label.

A scheme gives the number of parameters and a `Core.Ty` with zero-based
parameter indices. For identity, use `⟨1, .arr (.param 0) (.param 0)⟩`.
Then `lem_at% v [⟨Nat, 0⟩]` has type `Nat → Nat`. The type argument
supplies a carrier and a point. Lean checks arity and the function type.
For already constructed Core terms, [`lem_value%` and `lem_app%`][core]
remain available.

## What the proofs establish

* [`Parsed.basic_ok` and `Parsed.link_ok`][thms] identify the staged
  result with successful execution of the corresponding source linker.
  `Parsed.after_ok` identifies the new development with the result of
  `linkAfter` on the previous development. Each needs the success check
  for that call. Earlier adapters are not rerun.
* `Value.global_eq` relates the native value to the deep global at any
  Core type substitution and carrier assignment. The transport uses
  `Ty.denote_subst`. `Value.apply_eq` gives equal native values for
  aliases with the same scheme and canonical key in the same build.
* `NamedClaim.origin` identifies an active declaration in the inputs.
  `NamedClaim.holds_iff` relates the goal to evaluation of the checked
  body in its original runtime. The linker's `Claim.lowers` relates the
  source to the final Core term. To use a handwritten Lean lemma, prove
  an equation relating the imported function to the handwritten one,
  rewrite the goal, then apply the lemma.

The result concerns the designated runtime and the chosen source rules.
An adapter's justification is relative to those rules. The default hooks
install no extensions. A successful link supplies no claim proof, and
truth in this implementation alone does not establish institutional
entailment or a backend theorem.

## Replay and limits

The elaborator runs `Surface.parseFileNamed` to propose a syntax tree.
`lem_parse` checks equality of the entire result in the kernel. It
exposes the lexer calls that use character search and rewrites them
with Lean's `String.contains_char_eq`. The grammar, tokenization and
file scheduler all come from the common frontend. Keeping the checked
tree as data avoids repeating the parse during link and lookup.
`decide +kernel` checks success and `lem_rfl` submits reflexivity for
kernel conversion. A wrong equation fails at declaration checking.
For linker diagnostics inspect the `.error` of `linkFilesWith` or
`linkAfter` on the parsed inputs.

The macros require closed checks that reduce in the kernel. Large files,
opaque adapters and non-definitional equations can exceed those limits.
The explicit functions accept separately proved success witnesses.
Use ordinary Lean proofs for equations that need reasoning. Literal
imports read no ambient files. The examples exercise small batches with
default heartbeat and recursion limits.

```sh
lake build --wfail +Silmaril.Logic.Lem.Shallow.Examples
for part in Defs Notation Thms Examples; do
  lake env leanchecker "Silmaril.Logic.Lem.Shallow.$part" || exit 1
done
```

[defs]: ../../../Silmaril/Logic/Lem/Shallow/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Shallow/Thms.lean
[notation]: ../../../Silmaril/Logic/Lem/Shallow/Notation.lean
[examples]: ../../../Silmaril/Logic/Lem/Shallow/Examples.lean
[core]: ../../../Silmaril/Logic/Lem/Core/Notation.lean
[linker]: lem-elaboration.md
[comb]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L38-L39
