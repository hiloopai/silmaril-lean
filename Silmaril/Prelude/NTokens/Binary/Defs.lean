module

public import Silmaril.Prelude.NTokens.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! # N-ary ↔ binary token conversions (`Silmaril.NTokens.Binary`)

Conversions between `NTokens τ` (n-ary token storage) and `KTokens τ`
(canonical left-packed binary sequence). Both types share the same logical
token order: `toList` on either side produces the same `List τ`.

## Conversions

* `toKTokens t` — flatten the n-ary tree to a canonical binary sequence
  via `KTokens.ofList t.toList`.  For well-formed `t`, preserves token count,
  indexed lookup, and ordered denotation.
* `ofKTokens kt` — wrap a binary sequence as a flat n-ary branch of
  singleton leaves; each position `i` of `kt.toList` becomes `NTree.leaf v`.
  The result is always well-formed.

**No structural inverse**: `ofKTokens (toKTokens t)` is a flat branch and need
not equal the original tree `t`; only their `toList` denotations agree.
Similarly, `toKTokens (ofKTokens kt)` is the original sequence (up to
canonicality), but the round-trip `ofKTokens ∘ toKTokens` does not preserve
the n-ary tree structure.

## Projection seam

`toKTokens` and `ofKTokens` define the seam between n-ary and binary token
storage for later dual-indexed and dependent integration.  Callers may attach
byte-width information at `KTokens.toList` level without depending on the
n-ary internal representation.
-/

@[expose] public section
namespace Silmaril.NTokens

universe u
variable {τ : Type u}

/-- Flatten an n-ary token tree to a canonical left-packed binary sequence.
    Uses the in-order denotation; no internal tree structure is preserved.
    For well-formed `t`, the result has the same token count, denotation,
    and indexed lookup as `t`. -/
def toKTokens (t : NTokens τ) : KTokens τ := KTokens.ofList t.toList

/-- Lift a binary sequence to a flat n-ary branch of singleton leaves.
    The result is always well-formed; `toList` is preserved.
    Each `kt.toList[i]` becomes `NTree.leaf (kt.toList[i])` at child index `i`. -/
def ofKTokens (kt : KTokens τ) : NTokens τ :=
  let items := kt.toList
  NTree.branch (items.map NTree.leaf) (List.replicate items.length 1) items.length

end Silmaril.NTokens
