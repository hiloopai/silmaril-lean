module

public import Silmaril.Prelude.NTokens.Defs

/-! # Dual-indexed n-ary token storage (`Silmaril.NDualTokens`)

An `NDualTree τ` is an n-ary tree of `(value, width)` pairs caching **both** the
token count and total byte span at every branch node.

**Width** is an explicit `Nat` field on every leaf — explicit metadata supplied by the
caller.  Nothing in this module derives a width from the token value.

**Dual routing:**
* `getByToken?` routes by cached token counts (O(height) on raw trees).
* `getByByte?` routes by cached byte spans (O(height) on raw trees).
  Zero-width tokens are skipped: no byte offset falls strictly inside a zero-width span.

**Denotation:** `toList t : List (τ × Nat)` is the in-order list of (value, width) pairs.
Every other operation is specified relative to it.

**Canonical subtype:** `NDualTokens τ := { t : NDualTree τ // t.wf = true }`.
Well-formedness is proved once at construction; all operations are correct by construction.
Theorems live in `Thms`.

## Coordination interface (adapter and benchmark lanes — import `Defs` only)

Stable paths published for downstream use:
* `NDualTree τ` — n-ary tree with dual cached measures
* `NDualTree.tokenCount / byteSpan` — O(1) cached reads
* `NDualTree.toList` — in-order (value, width) denotation
* `NDualTree.wf` — cache-correctness check
* `NDualTree.getByToken? / getByByte?` — O(height) routing
* `NDualTokens τ` — well-formed subtype
* `NDualTokens.listGetByByte?` — denotational spec for byte lookup

**Byte width for arbitrary tokens** is always caller-supplied; this module never infers
it from the token value.  A source-witness API (`NDualTokens.ofNTokens`) is provided in
`Thms` for lifting a token-only tree with an explicit width function.
-/

@[expose] public section
namespace Silmaril

universe u
variable {τ : Type u}

/-! ## NDualTree: n-ary tree with dual cached measures -/

/-- An n-ary tree of `(value, width)` pairs.  Each leaf stores an explicit caller-supplied
byte width alongside its payload.  Branches cache per-child token counts, per-child byte
spans, total token count, and total byte span.

**Cache invariant (`wf`):** for every `branch cs ct cb tt tb`,
* `ct` and `cb` both have length `cs.length`;
* `ct[i] = cs[i].tokenCount` and `cb[i] = cs[i].byteSpan` for each `i`;
* `tt = ct.sum` and `tb = cb.sum`. -/
inductive NDualTree (τ : Type u) : Type u where
  /-- A single (value, width) payload.  Width is caller-supplied. -/
  | leaf (payload : τ) (width : Nat) : NDualTree τ
  /-- An n-ary branch.  `cs.length = 0` is an **empty branch**; `cs.length = 1` is unary.
      `childTokens` and `childBytes` are parallel to `cs`;
      `totalTokens` and `totalBytes` are their sums. -/
  | branch (cs : List (NDualTree τ))
      (childTokens childBytes : List Nat)
      (totalTokens totalBytes : Nat) : NDualTree τ
  deriving Inhabited

namespace NDualTree

/-! ## Cached measures -/

/-- The cached total token count. -/
def tokenCount : NDualTree τ → Nat
  | leaf _ _ => 1
  | branch _ _ _ tt _ => tt

/-- The cached total byte span (sum of leaf widths). -/
def byteSpan : NDualTree τ → Nat
  | leaf _ w => w
  | branch _ _ _ _ tb => tb

/-! ## Actual measures (bypass the cache) -/

mutual
  /-- Actual token count (each leaf = 1). -/
  def tokenMeasure : NDualTree τ → Nat
    | leaf _ _ => 1
    | branch cs _ _ _ _ => tokenMeasureList cs

  /-- Sum of `tokenMeasure` over a list of children. -/
  def tokenMeasureList : List (NDualTree τ) → Nat
    | [] => 0
    | c :: cs => tokenMeasure c + tokenMeasureList cs
end

mutual
  /-- Actual byte measure (each leaf contributes its `width`). -/
  def byteMeasure : NDualTree τ → Nat
    | leaf _ w => w
    | branch cs _ _ _ _ => byteMeasureList cs

  /-- Sum of `byteMeasure` over a list of children. -/
  def byteMeasureList : List (NDualTree τ) → Nat
    | [] => 0
    | c :: cs => byteMeasure c + byteMeasureList cs
end

/-! ## Well-formedness -/

mutual
  /-- `wf t = true` iff all cached measures agree with the actual token count and byte span:
      every branch's `childTokens` and `childBytes` lists both have length `cs.length`,
      `childTokens[i] = cs[i].tokenCount`, `childBytes[i] = cs[i].byteSpan`, and the
      sums equal the totals.  Leaves are always well-formed. -/
  def wf : NDualTree τ → Bool
    | leaf _ _ => true
    | branch cs ct cb tt tb =>
      cs.length == ct.length && cs.length == cb.length &&
      ct.sum == tt && cb.sum == tb &&
      wfChildren cs ct cb

  /-- Check all children element-by-element in parallel. -/
  def wfChildren : List (NDualTree τ) → List Nat → List Nat → Bool
    | [], [], [] => true
    | c :: cs, t :: ct, b :: cb =>
      c.wf && t == c.tokenCount && b == c.byteSpan && wfChildren cs ct cb
    | _, _, _ => false
end

/-! ## Denotation -/

mutual
  /-- The in-order list of (value, width) pairs.  Every other operation is specified
      relative to `toList`. -/
  def toList : NDualTree τ → List (τ × Nat)
    | leaf v w => [(v, w)]
    | branch cs _ _ _ _ => toListChildren cs

  /-- Concatenation of `toList` over a list of children. -/
  def toListChildren : List (NDualTree τ) → List (τ × Nat)
    | [] => []
    | c :: cs => toList c ++ toListChildren cs
end

/-! ## Well-formed constructors -/

/-- A well-formed empty branch: zero tokens, zero byte span. -/
def empty : NDualTree τ := branch [] [] [] 0 0

/-- A single-leaf tree.  Well-formed by construction. -/
def singleton (v : τ) (w : Nat) : NDualTree τ := leaf v w

/-- Build a well-formed n-ary branch from a Fin-indexed family of dual trees.
    Token and byte caches are computed from the children. -/
def ofFin (n : Nat) (children : Fin n → NDualTree τ) : NDualTree τ :=
  let ct := List.ofFn (fun i => (children i).tokenCount)
  let cb := List.ofFn (fun i => (children i).byteSpan)
  branch (List.ofFn children) ct cb ct.sum cb.sum

/-! ## Child routing -/

/-- Given a `childSize` list and global offset `k`, return `(i, localOffset)`:
    the index of the child owning position `k` and the local offset within it.
    Returns `none` if `k ≥ childSize.sum`.
    This is the same routing helper used by `NTree.findChild`. -/
def findChild (childSize : List Nat) (k : Nat) : Option (Nat × Nat) :=
  go childSize k 0
where
  go : List Nat → Nat → Nat → Option (Nat × Nat)
    | [], _, _ => none
    | s :: ss, k, base =>
      if k < s then some (base, k)
      else go ss (k - s) (base + 1)

/-! ## Token-indexed lookup -/

mutual
  /-- Look up by token index (routes by `childTokens` cache).
      Returns `(value, width)` at token position `k`, or `none` if `k ≥ tokenCount`.
      Uses cached token counts for routing; never flattens the tree. -/
  def getByToken? : NDualTree τ → Nat → Option (τ × Nat)
    | leaf v w, k => if k = 0 then some (v, w) else none
    | branch cs ct _ _ _, k =>
      match findChild ct k with
      | none => none
      | some (i, lk) => getAtToken? cs i lk

  /-- Linear child scan for `getByToken?`. -/
  def getAtToken? : List (NDualTree τ) → Nat → Nat → Option (τ × Nat)
    | [], _, _ => none
    | c :: _, 0, lk => getByToken? c lk
    | _ :: cs, i + 1, lk => getAtToken? cs i lk
end

/-! ## Byte-indexed lookup -/

mutual
  /-- Look up by byte offset (routes by `childBytes` cache).
      Returns `(value, width)` of the token whose span contains byte `b`,
      or `none` if `b ≥ byteSpan`.
      **Zero-width tokens are skipped**: no byte offset falls strictly inside a zero-width
      span (`b < 0` is vacuously false), so zero-width leaves are never returned here. -/
  def getByByte? : NDualTree τ → Nat → Option (τ × Nat)
    | leaf v w, b => if b < w then some (v, w) else none
    | branch cs _ cb _ _, b =>
      match findChild cb b with
      | none => none
      | some (i, lb) => getAtByte? cs i lb

  /-- Linear child scan for `getByByte?`. -/
  def getAtByte? : List (NDualTree τ) → Nat → Nat → Option (τ × Nat)
    | [] , _, _ => none
    | c :: _, 0, lb => getByByte? c lb
    | _ :: cs, i + 1, lb => getAtByte? cs i lb
end

end NDualTree

/-! ## NDualTokens: well-formed canonical subtype -/

/-- A well-formed n-ary dual token tree.  Well-formedness is established once at construction;
    `tokenCount`, `byteSpan`, `getByToken?`, and `getByByte?` are all correct by `Thms`. -/
def NDualTokens (τ : Type u) : Type u :=
  { t : NDualTree τ // t.wf = true }

namespace NDualTokens

/-- The underlying raw tree. -/
@[inline] def val (ts : NDualTokens τ) : NDualTree τ := ts.1

/-- The well-formedness certificate. -/
@[inline] def property (ts : NDualTokens τ) : ts.val.wf = true := ts.2

/-- The cached token count. -/
@[inline] def size (ts : NDualTokens τ) : Nat := ts.val.tokenCount

/-- The cached total byte span. -/
@[inline] def byteSpan (ts : NDualTokens τ) : Nat := ts.val.byteSpan

/-- In-order (value, width) denotation. -/
@[inline] def toList (ts : NDualTokens τ) : List (τ × Nat) := ts.val.toList

/-- Look up by token index. -/
@[inline] def getByToken? (ts : NDualTokens τ) (k : Nat) : Option (τ × Nat) :=
  ts.val.getByToken? k

/-- Look up by byte offset. -/
@[inline] def getByByte? (ts : NDualTokens τ) (b : Nat) : Option (τ × Nat) :=
  ts.val.getByByte? b

/-- The empty dual token tree. -/
@[inline] def empty : NDualTokens τ := ⟨NDualTree.empty, rfl⟩

/-- A single (value, width) token. -/
@[inline] def singleton (v : τ) (w : Nat) : NDualTokens τ := ⟨NDualTree.singleton v w, rfl⟩

/-- **Denotational spec for byte lookup:** scan left-to-right, decrement by each token's
    width.  For positive-width tokens, return the first one whose remaining offset is
    strictly less than its width.  Zero-width tokens are transparent (skipped). -/
def listGetByByte? (items : List (τ × Nat)) (offset : Nat) : Option (τ × Nat) :=
  go items offset
where
  go : List (τ × Nat) → Nat → Option (τ × Nat)
    | [], _ => none
    | (v, w) :: rest, off =>
      if 0 < w && off < w then some (v, w)
      else go rest (off - w)

end NDualTokens

end Silmaril
