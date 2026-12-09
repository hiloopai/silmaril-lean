module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Formats.Tokenization.Defs

/-! # Fixed-width token spelling (`Silmaril.Formats.Tokenization.Page`)

A **fixed-width token family** is a `Tokenization.Family` whose spellings all have
length `n`: the bytes of `PageLike.toList (encode token)` for each token.

```
def fixedWidth (encode : Token → P) : Tokenization.Family Token :=
  Tokenization.graph (fun t => PageLike.toList (encode t))
```

This is `Tokenization.graph` applied to `PageLike.toList ∘ encode`. Every token maps
to exactly one `n`-byte spelling.

## Import policy

This file imports from both regions:
- `Silmaril.Prelude.Page.Defs` — Prelude region.
- `Silmaril.Formats.Tokenization.Defs` — Formats region.

It lives in the **Formats** region. The dependency runs Formats → Prelude;
the Prelude does **not** import this file, so no Prelude → Formats edge is introduced.

## Properties

- **`HasSpelling`**: every token has a spelling (its `toList`-encoded page bytes).
- **`Positive`** when `0 < n`: every spelling is nonempty.
- Each spelling has exactly `n` bytes: see `fixedWidth_length_eq`.

## Page-as-token family

`pageSpelling : Family P` is the named variant for the case `Token = P`:
each page token `p` spells exactly `PageLike.toList p`.

```
pageSpelling = fixedWidth (@id P)
pageSpelling p bs ↔ bs = PageLike.toList p   -- pageSpelling_iff
(pageSpelling p bs).length = n               -- pageSpelling_length_eq
```
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

open Silmaril

universe u v

variable {Token : Type u} {P : Type v} {n : Nat} [PageLike P n]

/-- The fixed-width spelling family induced by a `PageLike` encoder.

`fixedWidth encode token bytes` holds iff `bytes = PageLike.toList (encode token)`.
This equals `Tokenization.graph (PageLike.toList ∘ encode)`. -/
def fixedWidth (encode : Token → P) : Family Token :=
  graph (fun t => PageLike.toList (encode t))

/-- Every token has a spelling: its encoded page bytes. -/
theorem fixedWidth_hasSpelling (encode : Token → P) : HasSpelling (fixedWidth encode) :=
  fun _ => ⟨_, rfl⟩

/-- Every spelling of a fixed-width family has exactly `n` bytes. -/
theorem fixedWidth_length_eq (encode : Token → P) {token : Token} {bytes : Bytes}
    (h : fixedWidth encode token bytes) : bytes.length = n := by
  simp only [fixedWidth, graph] at h
  exact h ▸ PageLike.length_toList (encode token)

/-- For `0 < n`, every fixed-width spelling is nonempty. -/
theorem fixedWidth_positive (encode : Token → P) (hn : 0 < n) :
    Positive (fixedWidth encode) :=
  fun _token bytes h heq => by
    simp only [fixedWidth, graph] at h
    have hlen := PageLike.length_toList (encode _token)
    subst h; simp only [heq, List.length_nil] at hlen; omega

/-! ## Page-as-token family

When the token type **is** a `PageLike` page (`Token = P`), the canonical
spelling is `PageLike.toList p` — the page's own byte sequence.
This is `fixedWidth id`, the fixed-width family for the identity encoder. -/

/-- The direct page-as-token spelling: token `p` spells `PageLike.toList p`.

`pageSpelling = fixedWidth id`. Every spelling has exactly `n` bytes. -/
def pageSpelling : Family P := fixedWidth (@id P)

/-- `pageSpelling p bs` holds iff `bs = PageLike.toList p`. -/
theorem pageSpelling_iff {p : P} {bs : Bytes} :
    pageSpelling p bs ↔ bs = PageLike.toList p :=
  Iff.rfl

/-- Every `pageSpelling` spelling has exactly `n` bytes. -/
theorem pageSpelling_length_eq {p : P} {bs : Bytes}
    (h : pageSpelling p bs) : bs.length = n :=
  fixedWidth_length_eq id h

/-- Every page has a `pageSpelling`: its own `toList`. -/
theorem pageSpelling_hasSpelling : HasSpelling (pageSpelling (P := P) (n := n)) :=
  fixedWidth_hasSpelling id

end Silmaril.Formats.Tokenization
