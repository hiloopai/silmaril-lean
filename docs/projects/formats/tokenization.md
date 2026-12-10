# List-byte token denotation and consumption

Import `Silmaril.Formats.Tokenization.Thms` for the public API in
`Silmaril.Formats.Tokenization`. The definitions and the two executable modules
have only Lean core dependencies, and can also be imported directly.

- `Defs` defines `Bytes = List UInt8`, `Family Token` and the list denotation
  `lift`. A spelling may be empty, and one token may have several spellings.
  `Refines` is pointwise inclusion, with `meet` and `join` as intersection
  and union.
- `Total` provides `encodeList` for a total choice of literal spelling.
  `graph` supplies its relational specification. `encodeList_sound` and
  `encodeList_complete` lift the two directions of refinement separately.
- `Partial` provides `consumeLiteral` and `consumeList`. The caller supplies
  the expected tokens and, for `consumeList`, the one-token consumer.
  Success returns the untouched postfix, and a failure at any token returns
  `none`. `consumeList_literals` equates sequential literal consumption with
  consuming the concatenated literal.
- `Thms` proves list composition, preservation of `HasSpelling`, and the
  relational laws for consumption. Instantiate `Postfix`, `Count` or
  `ConsumedPrefix` with either `R token` or `lift R tokens`. Counts must be
  within the input length. The conversion theorems recover a prefix by taking
  the consumed count and recover a postfix by dropping it.

The lift of the pointwise meet uses common token boundaries. Each family
can separately admit the same bytes with different boundaries, so intersecting
after lifting can admit more. The lift of the pointwise join allows a different
choice of family at each token, so it can admit more than the union of the two
lifts. Both strict inclusions have checked witnesses.

`PrefixCoherent` requires each fixed token's spellings to be prefix-free.
An Option-valued consumer that satisfies `Complete` must have this property.
If the one-token consumer satisfies `Sound` and `Complete`, its sequential
lift satisfies both. A successful nonempty token list strictly shortens the
input when all admitted spellings are nonempty (`Positive`). Empty spellings
can succeed with the original input as postfix.

```sh
lake build --wfail +Silmaril.Formats.Tokenization.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/formats/tokenization/Regression.lean
```
