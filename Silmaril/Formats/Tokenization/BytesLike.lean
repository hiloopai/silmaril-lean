module

public import Silmaril.Formats.Tokenization.TokenListLike
public import Silmaril.Prelude.Bytes.Like

import Silmaril.Prelude.Tokens.KernelLike

/-! # BytesLike adapter for token-sequence representations

This module bridges `Silmaril.Formats.Tokenization` and `Silmaril.BytesLike`.
Given a token family `R : Family Token` and a type `Seq` with a `TokenListLike`
instance, the named adapter `toBytesLike R` builds a `BytesLike Seq` whose
denotation is exactly `Tokenization.denote R`: a byte string `bs` spells `value`
iff `bs` is the concatenation of `R`-spellings of the projected token list
`TokenListLike.toTokenList value`, in token order.

## No blanket instance

The adapter is a **named function** `toBytesLike R : BytesLike Seq`, not a global
`instance`. Registering it globally would silently override direct byte denotations
(e.g. the `ByteArray` or `KBytes` instances already in `BytesLike`) for any
representation that happens to have a `TokenListLike` instance. Callers opt in
explicitly:
```lean
-- at command level:
local instance : BytesLike Seq := toBytesLike R
-- or in a term / tactic block:
letI : BytesLike Seq := toBytesLike R
```

## Alignment law

`toBytesLike_encodeList_sound`: when `encode : Token → List UInt8` is a sound
encoder for each token of `R` (i.e. `Refines (graph encode) R`), the concatenation
`encodeList encode (toTokenList value)` is a valid byte spelling of `value` under
`toBytesLike R`. Stated directly on `denote R` (which equals `(toBytesLike R).denote`
after unfolding the `@[reducible]` def) to avoid elaboration ambiguity when two
`toBytesLike` instances appear in the same type.

`toBytesToList` turns the same evidence into a `BytesToList` instance, giving a
total byte projection compatible with `toBytesLike`.

## KTokens UInt8 example

A `KTokens UInt8` value, together with the byte-singleton family
`graph (fun t : UInt8 => [t])`, denotes as the flattened token list —
the simplest non-trivial case of the adapter. The example at the end of this module
shows the adapter, the total encoder, and a concrete denotation soundness witness
at the `KTokens` level, using the `TokenListLike (KTokens τ) τ` instance from
`Silmaril.Prelude.Tokens.KernelLike` (merged in #6679).
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u v

variable {Token : Type v} {Seq : Type u} [TokenListLike Seq Token]

/-- Named adapter: produce a `BytesLike Seq` from a token family `R`.

The denotation is `Tokenization.denote R`: `bs` spells `value` iff `bs` is the
concatenation of `R`-spellings of `TokenListLike.toTokenList value`, in order.

**Not** a global instance — see module docstring. Bring it into scope locally:
`local instance : BytesLike Seq := toBytesLike R` (command level), or
`letI : BytesLike Seq := toBytesLike R` (term / tactic). -/
@[reducible] def toBytesLike (R : Family Token) : BytesLike Seq where
  denote := Tokenization.denote R

/-- Refining the token family `R` to `S` refines the adapted sequence denotation
pointwise: any spelling under `toBytesLike R` is also a spelling under `toBytesLike S`.

Stated as `Refines (denote R) (denote S)` (which equals `Refines (toBytesLike R).denote
(toBytesLike S).denote` via `@[reducible]`) to avoid elaboration merging the two
`@[reducible]` instances when both appear in the same type. -/
theorem toBytesLike_refines {R S : Family Token} (h : Refines R S) :
    Refines (denote (Seq := Seq) R) (denote S) :=
  denote_mono h

/-- **Alignment / soundness law.**

If `encode : Token → List UInt8` is a sound token encoder for `R`
(`Refines (graph encode) R`: for every token `t`, `encode t` is an `R`-spelling of `t`),
then the concatenation of encoded tokens is a valid byte spelling of `value`
under the adapted `BytesLike`:
```
denote R value (encodeList encode (toTokenList value))
```
(Equivalently: `(toBytesLike R).denote value (encodeList encode (toTokenList value))`.) -/
theorem toBytesLike_encodeList_sound {R : Family Token} {encode : Token → List UInt8}
    (h : Refines (graph encode) R) (value : Seq) :
    denote R value (encodeList encode (TokenListLike.toTokenList value)) :=
  denote_encodeList_sound h rfl

/-- Construct a total `BytesToList` from a sound token encoder for `R`.

The projection is `toByteList value := encodeList encode (toTokenList value)`; soundness
follows from `toBytesLike_encodeList_sound`. -/
@[reducible] def toBytesToList {R : Family Token} {encode : Token → List UInt8}
    (h : Refines (graph encode) R) : @BytesLike.BytesToList Seq (toBytesLike R) := by
  haveI : BytesLike Seq := toBytesLike R
  exact {
    toByteList := fun value => encodeList encode (TokenListLike.toTokenList value)
    sound := fun value => denote_encodeList_sound h rfl
  }

end Silmaril.Formats.Tokenization

/-! ## Example: `KTokens UInt8` with the byte-singleton family -/

namespace Silmaril.Formats.Tokenization.KTokensExample

open Silmaril Silmaril.Formats.Tokenization

/-- The byte-singleton token family: each `UInt8` token spells its singleton byte list. -/
private def byteSingleton : Family UInt8 := graph (fun t : UInt8 => [t])

/-- `BytesLike (KTokens UInt8)` via the byte-singleton family. -/
@[reducible] private def kTokensBytesLike : BytesLike (KTokens UInt8) :=
  toBytesLike byteSingleton

/-- Total byte projection for `KTokens UInt8`: flatten the token list.
`toByteList (KTokens.ofList ts) = ts.flatMap (fun t => [t]) = ts`. -/
@[reducible] private def kTokensBytesToList :
    @BytesLike.BytesToList (KTokens UInt8) kTokensBytesLike := by
  haveI : BytesLike (KTokens UInt8) := kTokensBytesLike
  exact {
    toByteList := fun value =>
      encodeList (fun t : UInt8 => [t]) (TokenListLike.toTokenList value)
    sound := fun value => denote_encodeList_sound (fun ⦃_⦄ ⦃_⦄ h => h) rfl
  }

/-- Denotation soundness: `[0x41, 0x42, 0x43]` is a valid byte spelling of
`KTokens.ofList [0x41, 0x42, 0x43]` under the byte-singleton family. -/
private theorem kTokens_ofList_denote :
    kTokensBytesLike.denote (KTokens.ofList [0x41, 0x42, 0x43]) [0x41, 0x42, 0x43] := by
  show lift byteSingleton
      (TokenListLike.toTokenList (KTokens.ofList [0x41, 0x42, 0x43] : KTokens UInt8))
      [0x41, 0x42, 0x43]
  rw [KTokens.toTokenList_ofList]
  exact ⟨[0x41], _, rfl, ⟨[0x42], _, rfl, ⟨[0x43], _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩

end Silmaril.Formats.Tokenization.KTokensExample
