# Three presentations of Forth words

The [language definitions](../../../Silmaril/Calculi/Forth/Languages/Defs.lean)
and [translations](../../../Silmaril/Calculi/Forth/Languages/Maps.lean)
extend the [Forth machine](forth.md). There is one evaluator for all three
presentations.

| Language | Public program tokens | Dictionary |
| --- | --- | --- |
| `RawLanguage` | Any type, with a total decoder to an explicit instruction | Supplied by the decoded model. `ofDictionary` also accepts raw token bodies. |
| `NamedLanguage` | Exactly `Atom ⊕ Name`. An atom is literal data and a symbol invokes a binding. | A body of named tokens, a native primitive entry, or a native conditional entry. |
| `Presentation` | Literal, call, explicit primitive, or branch with two destinations | Any partial map from names to explicit code. |

The raw decoder may identify multiple tokens or leave some instructions
unrepresentable. Decoding a token produces one instruction. Lexing,
malformed input and macro expansion are outside this interface. The
integer text compiler is a separate front end.

## Functors and program translations

Each row is a Mathlib category. A raw arrow contains a strict map of the
decoded models and a token function that commutes with decoding. A named
arrow is a strict map of the expanded models. Strict maps commute with
lookup, primitive interpretation and the flag test.

| From | To | Functor and program translation |
| --- | --- | --- |
| Raw | Explicit | `RawLanguage.expose` retains the model. `lower` decodes the token list. |
| Explicit | Raw | `Presentation.raw` takes explicit instructions as tokens with the identity decoder. |
| Named | Raw | `NamedLanguage.raw` takes atoms and symbols as tokens with the literal/call decoder. |
| Named | Explicit | `NamedLanguage.expose` lowers definitions and expands each native entry to a one-instruction body. |
| Explicit | Named | `Presentation.hide` uses `nameCode` and installs native definitions for the new names. |
| Raw | Named | `RawLanguage.hide` composes exposure with hiding. Programs use `nameCode (lower ws)`. |

`RawLanguage.decoding` and `Presentation.naming` are natural transformations
of program functors. Translating a program and mapping its alphabets in
either order yields the same list. `RawLanguage.homEquiv` shows that a
model map into an identity-decoded language determines a unique raw
arrow. It does not require the source decoder to be injective.

Hiding uses disjoint symbols `original n`, `builtin p` and `select y n`.
For example, an explicit duplicate instruction becomes a **call** to a
symbol whose dictionary entry runs duplicate. The same rewrite applies
inside every original body. A literal of the same spelling remains an
atom. `Presentation.wordEquiv` inverts the token translation for this
generated alphabet. Hiding and exposure need not recover the same
dictionary or the same runtime costs.

## Cost and observations

The [operational theorems](../../../Silmaril/Calculi/Forth/Languages/Thms.lean)
count transitions of the existing machine. Decoding is outside the fuel
budget. Exposing either syntax or giving explicit code an identity decoder
preserves the exact bounded result. The `run_map` laws cover maps inside
the raw and named categories as well.

Hiding a successful primitive adds a dispatch and a return. A conditional
gets an extra dispatch before choosing a destination and an extra return
from its native entry. The proof relates continuation stacks with these
extra frames, including nested and recursive calls.

* `hide_align` matches the observation at source budget `n` at some
  named budget `k` between `n` and `3 * n`.
* `hide_forward` transfers any terminal result at `n` to `3 * n`.
  `hide_backward` recovers a terminal source result at the same budget
  as a terminal named run.
* `hide_eval_iff` preserves and reflects finite outcomes, including
  faults. `hide_diverges_iff` preserves and reflects exhaustion at every
  budget. `RawLanguage.hide_iff` gives both directions for raw programs.

The theorems allow infinite dictionaries, mutual recursion and missing
names. The bound does not measure time spent in a decoder or a primitive.

## Check

```sh
lake build --wfail +Silmaril.Calculi.Forth.Languages.Thms +Silmaril.Calculi.Forth.Languages.Examples
```

The [executable examples](../../../Silmaril/Calculi/Forth/Languages/Examples.lean)
use literal and symbol homonyms, aliased instruction numbers, a named
native operation, too little fuel, underflow, missing symbols and
recursive factorial.
