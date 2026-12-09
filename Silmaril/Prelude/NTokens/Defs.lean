module

public import Silmaril.Prelude.NTree.Defs

/-! # N-ary token storage (`Silmaril.NTokens`)

`NTokens τ` is a **token-only** n-ary tree: each leaf holds one token of type `τ`,
and every branch caches per-child **token counts** (not byte offsets).  Leaves are single
tokens; the byte width of a token is an external parameter never stored here.

## Design
`NTokens τ := NTree τ`, specialised with `leafSize _ := 1`.  The measure is the total
token count; the cache is correct iff `cachedSize = tokenCount` for every branch.

## Key operations
* `NTokens.leaf t` – wrap one token.
* `NTokens.branch n cs csz tot` – n-ary branch with cached token counts.
* `NTokens.tokenCount` – the cached total token count.
* `NTokens.wf` – Bool check that all caches agree with the token count.
* `NTokens.toList` – the in-order list of tokens (specification of everything else).
* `NTokens.get?` – lookup token at index `k`; routes by cached counts, never flattens.
* `NTokens.byteOffset` – byte offset of token `k` given an external width `w`.

## Token vs byte measure
Only token counts are cached here.  To route by byte position with a uniform byte width `w`,
compute `NTokens.get? t (k / w)` and use the within-token position `k % w`.  A dual cache
variant (caching both counts and byte offsets) is a follow-up.
-/

@[expose] public section
namespace Silmaril

universe u

/-- An n-ary tree of tokens.  Each leaf holds one token; branches cache token counts.
    `NTokens τ := NTree τ` with the token-count measure (`leafSize _ = 1`). -/
abbrev NTokens (τ : Type u) := NTree τ

namespace NTokens

variable {τ : Type u}

/-! ## Measure: `leafSize _ = 1` -/

/-- The token-count leaf-size function (every leaf contributes 1 token). -/
@[inline] def tokenLeafSize : τ → Nat := fun _ => 1

/-- The actual token count of `t` (without using the cache). -/
@[inline] def tokenMeasure : NTokens τ → Nat := NTree.measure tokenLeafSize

/-- The cached token count: 1 for a leaf, `totalSize` for a branch. -/
def tokenCount : NTokens τ → Nat
  | NTree.leaf _ => 1
  | NTree.branch _ _ tot => tot

/-! ## Well-formedness -/

/-- `wf t = true` iff all branch caches equal the actual token counts. -/
@[inline] def wf : NTokens τ → Bool := NTree.wf tokenLeafSize

/-! ## Denotation -/

/-- The in-order list of tokens.  Specification of every other operation. -/
@[inline] def toList : NTokens τ → List τ := NTree.toList (fun tok => [tok])

/-! ## Indexed lookup -/

/-- The leaf-get function: returns the token for local offset 0, `none` otherwise.
    Exposed so that `Proofs.Prelude.NTokens` can prove `get?_spec` via `NTree.get?_eq`. -/
@[inline] def tokenLeafGet (k : Nat) (p : τ) : Option τ :=
  if k = 0 then some p else none

/-- Look up the token at index `k`.  For well-formed trees, equals `toList t [k]`.
    Uses cached token counts for routing; no flattening. -/
@[inline] def get? : NTokens τ → Nat → Option τ := NTree.get? tokenLeafGet

/-! ## Constructors -/

/-- The empty token tree (zero tokens). -/
@[inline] def empty : NTokens τ := NTree.empty

/-- A tree containing exactly one token `tok`. -/
@[inline] def singleton (tok : τ) : NTokens τ := NTree.leaf tok

/-- Build a well-formed n-ary branch from a Fin-indexed family of token trees. -/
def ofFin (n : Nat) (children : Fin n → NTokens τ) : NTokens τ :=
  let csz := List.ofFn (fun i => (children i).tokenCount)
  let tot := csz.sum
  NTree.branch (List.ofFn children) csz tot

/-! ## Byte offsets given an external token width -/

/-- The byte offset of token `k`, given that each token occupies `w` bytes.
    When `w = 0` (zero-width tokens) every token maps to offset 0. -/
@[inline] def byteOffset (w k : Nat) : Nat := k * w

/-- The token index at byte offset `b`, given width `w`.  Returns the index and the
    within-token offset.  Meaningful when `w > 0`. -/
@[inline] def tokenAtByte (w : Nat) (b : Nat) : Nat × Nat := (b / w, b % w)

end NTokens

end Silmaril
