module

public import Init.Data.List.Basic

/-! # Generic n-ary tree with Nat cache (`Silmaril.NTree`)

An `NTree α` is an n-ary tree:
* `leaf payload` holds one payload.  **Leaves are single payloads**, not chunks; a leaf
  contributes `leafSize payload` to any measure.
* `branch cs childSize totalSize` has `cs.length` children with per-child and total cached
  sizes.

`NTree` is the shared **raw cache core** for `NTokens` (token-count measure, every leaf
contributes 1) and `NBytes` (byte-length measure, leaf `(n, _)` contributes `n`).  Keeping
`leafSize` as a parameter maintains type-safety: there is no fake byte value stored in a
token-only cache, and vice versa.

## Operations
* `NTree.measure leafSize t` – the actual size, bypassing the cache.
* `NTree.wf leafSize t` – `true` iff all caches agree with `measure`.
* `NTree.toList leafItems t` – in-order denotation; specification of every other operation.
* `NTree.get? leafGet t k` – routed lookup at position `k`; uses cached sizes, never flattens.
* `NTree.findChild csz k` – child-routing helper: returns `(i, localOffset)`.
* `NTree.getAt? leafGet cs i lk` – linear child-index lookup helper for `get?`.

## Implementation note
Children are stored as `List (NTree α)` so structural recursion on the list works naturally.
The `Fin`-indexed view is provided through `NTree.arity`, `NTree.child`, and `NTree.mkFromFin`.
A genuine Fin-backed representation lives in `Silmaril.NTree.FinDefs`.
-/

@[expose] public section
namespace Silmaril

universe u v

/-- An n-ary tree.  `branch cs childSize totalSize` has `cs.length` children; `childSize`
    and `totalSize` cache their per-child and total sizes.  Use `NTree.wf` to check the cache
    against an external `leafSize`. -/
inductive NTree (α : Type u) : Type u where
  /-- A single payload.  Leaves are single payloads. -/
  | leaf (payload : α)
  /-- An n-ary branch.  `cs.length = 0` is an empty branch; `cs.length = 1` is unary. -/
  | branch (cs : List (NTree α)) (childSize : List Nat) (totalSize : Nat)
  deriving Inhabited

namespace NTree

variable {α : Type u} {β : Type v}

/-! ## Measure (actual size, bypassing the cache) -/

mutual
  /-- The actual measure of `t` under `leafSize`.  This is the specification of the cache. -/
  def measure (leafSize : α → Nat) : NTree α → Nat
    | leaf p => leafSize p
    | branch cs _ _ => measureList leafSize cs

  /-- The sum of `measure leafSize` over a list of trees. -/
  def measureList (leafSize : α → Nat) : List (NTree α) → Nat
    | [] => 0
    | c :: rest => measure leafSize c + measureList leafSize rest
end

/-! ## Well-formedness -/

mutual
  /-- `wf leafSize t = true` iff all cached sizes agree with `measure leafSize`:
      every branch's `childSize` list has length `cs.length`, each `childSize[i] =
      measure leafSize cs[i]`, and `totalSize = childSize.sum`. -/
  def wf (leafSize : α → Nat) : NTree α → Bool
    | leaf _ => true
    | branch cs csz tot =>
      cs.length == csz.length && csz.sum == tot &&
      wfChildren leafSize cs csz

  /-- Check the parallel lists element-by-element. -/
  def wfChildren (leafSize : α → Nat) : List (NTree α) → List Nat → Bool
    | [], [] => true
    | c :: cs, s :: ss =>
      c.wf leafSize && s == c.measure leafSize && wfChildren leafSize cs ss
    | _, _ => false
end

/-! ## Well-formed constructors -/

/-- A well-formed empty branch: zero children, zero size. -/
def empty : NTree α := branch [] [] 0

/-- A well-formed leaf-only singleton (wrapped in a branch of arity 1). -/
def singleton (leafSize : α → Nat) (p : α) : NTree α :=
  let s := leafSize p
  branch [leaf p] [s] s

/-! ## Arity and Fin-indexed access -/

/-- The number of immediate children (`0` for a leaf). -/
def arity : NTree α → Nat
  | leaf _ => 0
  | branch cs _ _ => cs.length

/-- The `i`-th child (Fin-indexed).  For a leaf, `Fin.elim0` applies. -/
def child (t : NTree α) (i : Fin t.arity) : NTree α :=
  match t, i with
  | leaf _, i => Fin.elim0 i
  | branch cs _ _, i => cs.get ⟨i.val, i.isLt⟩

/-- Build a **list-backed** branch from a `Fin`-indexed family.
    The children are immediately converted to `List (NTree α)` via `List.ofFn`.
    This is a smart constructor for the list-backed `NTree`, **not** a genuine
    Fin-backed representation.  For a genuine `Fin`-backed type see `NTreeFin`
    in `Silmaril.Prelude.NTree.FinDefs`. -/
def mkFromFin (n : Nat) (children : Fin n → NTree α)
    (childSize : Fin n → Nat) (totalSize : Nat) : NTree α :=
  branch (List.ofFn children) (List.ofFn childSize) totalSize

/-! ## Denotation -/

mutual
  /-- The in-order denotation with per-leaf expansion `leafItems`.
      Every other operation is specified relative to `toList leafItems`.
      For a leaf, the expansion is `leafItems payload`; for a branch, it is
      the concatenation of expansions of all children. -/
  def toList (leafItems : α → List β) : NTree α → List β
    | leaf p => leafItems p
    | branch cs _ _ => toListChildren leafItems cs

  /-- The concatenation of `toList leafItems` over a list of trees. -/
  def toListChildren (leafItems : α → List β) : List (NTree α) → List β
    | [] => []
    | c :: rest => toList leafItems c ++ toListChildren leafItems rest
end

/-- `toList` restricted to the identity expansion: each leaf contributes `[payload]`. -/
def toLeafList : NTree α → List α := toList (fun p => [p])

/-! ## Routing and indexed lookup -/

/-- Given a `childSize` list and global offset `k`, return `(i, localK)`: the index of the
    child containing position `k` and the local offset within it.  Returns `none` if
    `k ≥ childSize.sum`.  Uses only the cached sizes; no flattening. -/
def findChild (childSize : List Nat) (k : Nat) : Option (Nat × Nat) :=
  go childSize k 0
where
  go : List Nat → Nat → Nat → Option (Nat × Nat)
    | [], _, _ => none
    | s :: ss, k, base =>
      if k < s then some (base, k)
      else go ss (k - s) (base + 1)

mutual
  /-- Look up position `k` in `t` using the cached offsets.  `leafGet k p` determines the result
      when routing reaches a leaf `p` at local offset `k` (the token for `k = 0`, or the byte at
      position `k` for bytes trees).  Routing uses `childSize` caches throughout; no flattening. -/
  def get? (leafGet : Nat → α → Option β) : NTree α → Nat → Option β
    | leaf p, k => leafGet k p
    | branch cs csz _, k =>
      match findChild csz k with
      | none => none
      | some (i, localK) => getAt? leafGet cs i localK

  /-- Linear child-index scan helper for `get?`.  Accesses the `i`-th tree in `cs`
      by counting through the list structurally, so termination is transparent to Lean. -/
  def getAt? (leafGet : Nat → α → Option β) : List (NTree α) → Nat → Nat → Option β
    | [], _, _ => none
    | c :: _, 0, lk => get? leafGet c lk
    | _ :: cs, i + 1, lk => getAt? leafGet cs i lk
end

/-! ## Cached size (for follow-up adapters) -/

/-- The cached total size.  For a leaf, returns 1 as a placeholder (the payload contributes
    `leafSize p`, but that is not stored here); use `measure leafSize` or the specialized
    `NTokens.tokenCount` / `NBytes.byteLen` for meaningful values. -/
def cachedSize : NTree α → Nat
  | leaf _ => 1
  | branch _ _ total => total

end NTree

end Silmaril
