module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Span.KBytes.Defs
public import Silmaril.Formats.Footprint.Defs

/-! # Relative concrete syntax trees

A `RCST Ann Val` is a typed tree in which internal nodes carry an annotation
and an absolute source span, while leaves are either:

- **supplied**: a caller-provided value together with its absolute span, or
- **ref**: a `Span.Relative` encoding the leaf's position relative to the
  root node's span (the value has been erased or not yet materialised).

## Structural distinction

`supplied` and `ref` are distinct constructors. A `ref` leaf does not contain
a value and cannot be confused with a `supplied` leaf that has empty content.
Unknown/dropped source content stays `ref`; callers must explicitly reconstruct
before reading leaf bytes.

## Shape-preserving operations

`RCST.erase root tree` replaces every `supplied` leaf with a `ref`, recording
the relative span. `RCST.reconstruct source root erased` replaces every `ref`
with a `supplied` by slicing a byte source. The annotation, span, and child
structure at every node are preserved by both operations.

`eraseAll` and `reconstructAll` are the inductive lifts over `List (RCST …)`,
used by the full-tree coherence law.

## Coherence guarantee

After `erase root tree = some erased`, calling `reconstruct source root erased`
recovers byte values exactly when every leaf's absolute span fits `source`.
See `Silmaril.Formats.RelativeCST.Thms` for the full statement.

## ASTObs and Footprint

`ASTObs` packages span/child-count/leaf queries and a `footprint` function that
maps a node to a `Footprint.Footprint`, connecting generic AST observation to
loss-aware coverage. The `footprint` field returns a **complete** footprint for
nodes whose span is fully known and an **incomplete** footprint when content may be
missing.

## Efficient checked windows

`RCST.window source tree` slices the source byte array at a node's span after
checking `Fits`; it short-circuits without allocation on failure. -/

@[expose] public section

namespace Silmaril.Formats.RelativeCST

universe u v v'

/-- A leaf: either a caller-supplied value with its absolute span, or an
unresolved reference expressed relative to the containing root span.

The two constructors are intentionally distinct: a `ref` does not contain a
value and cannot be confused with a `supplied` leaf that has empty content.
Callers must reconstruct before reading leaf bytes. -/
inductive CSLeaf (Val : Type v) where
  | supplied (abs : Span.Absolute) (value : Val)
  | ref      (rel : Span.Relative)
  deriving Repr

/-- A relative CST: internal nodes carry an annotation and an absolute span;
leaves are `CSLeaf`. -/
inductive RCST (Ann : Type u) (Val : Type v) where
  | leaf (l : CSLeaf Val)
  | node (ann : Ann) (span : Span.Absolute) (children : List (RCST Ann Val))
  deriving Repr

variable {Ann : Type u} {Val : Type v}

namespace RCST

/-- The source span of a subtree: defined for nodes and supplied leaves, absent for refs. -/
def span? : RCST Ann Val → Option Span.Absolute
  | .leaf (.supplied abs _) => some abs
  | .leaf (.ref _)          => none
  | .node _ span _          => some span

/-- Shape-preserving map over leaves without changing structure or spans. -/
def mapLeaves {Val' : Type v'} (f : CSLeaf Val → CSLeaf Val') : RCST Ann Val → RCST Ann Val'
  | .leaf l      => .leaf (f l)
  | .node a s cs => .node a s (cs.map (mapLeaves f))

/-! Erase concrete leaf values, encoding positions as relative spans from `root`.
Returns `none` when a supplied leaf does not lie within `root`. -/
mutual
  def erase (root : Span.Absolute) : RCST Ann Val → Option (RCST Ann Unit)
    | .leaf (.supplied abs _) =>
        (Span.Relative.erase root abs).map (fun rel => .leaf (.ref rel))
    | .leaf (.ref rel) => some (.leaf (.ref rel))
    | .node a span cs  =>
        eraseAll root cs >>= fun cs' => some (.node a span cs')

  def eraseAll (root : Span.Absolute) : List (RCST Ann Val) → Option (List (RCST Ann Unit))
    | []      => some []
    | c :: cs => do
        let c'  ← erase root c
        let cs' ← eraseAll root cs
        return c' :: cs'
end

/-! Reconstruct leaf values by slicing source at each ref's absolute span.
Returns `none` when any ref does not fit within `source`. -/
-- Note: `do`/bind notation is avoided here because `source.sliceSpan? abs` is
-- `Option.{0} KBytes` (universe 0) while the outer Option would be `Option.{u}`.
-- Explicit `match` bypasses the monadic universe unification constraint.
mutual
  def reconstruct (source : KBytes) (root : Span.Absolute) :
      RCST Ann Unit → Option (RCST Ann KBytes)
    | .leaf (.ref rel) =>
        match rel.reconstruct root with
        | none => none
        | some abs =>
          match source.sliceSpan? abs with
          | none => none
          | some bytes => some (.leaf (.supplied abs bytes))
    | .leaf (.supplied abs _) =>
        match source.sliceSpan? abs with
        | none => none
        | some bytes => some (.leaf (.supplied abs bytes))
    | .node a span cs =>
        match reconstructAll source root cs with
        | none => none
        | some cs' => some (.node a span cs')

  def reconstructAll (source : KBytes) (root : Span.Absolute) :
      List (RCST Ann Unit) → Option (List (RCST Ann KBytes))
    | []      => some []
    | c :: cs =>
        match reconstruct source root c with
        | none => none
        | some c' =>
          match reconstructAll source root cs with
          | none => none
          | some cs' => some (c' :: cs')
end

/-- Checked window: slice `source` at a node's span; returns `none` for leaves and
when the span does not fit the source. -/
def window (source : KBytes) : RCST Ann Val → Option KBytes
  | .node _ span _ => source.sliceSpan? span
  | _              => none

/-- Collect the file-tagged footprint of a tree under `fileId`. Each `supplied`
leaf contributes a complete single-span range; each `ref` leaf contributes a
partial (unknown) range; the whole is merged through the tree. -/
def footprint {FileId : Type u} [DecidableEq FileId]
    (fileId : FileId) : RCST Ann Val → Footprint.Footprint FileId
  | .leaf (.supplied abs _) =>
      Footprint.Footprint.singleton ⟨fileId, abs⟩
  | .leaf (.ref _) =>
      { coverage := .incomplete, ranges := [] }
  | .node _ _ cs =>
      cs.foldl (fun acc c => acc.merge (footprint fileId c))
        { coverage := .complete, ranges := [] }

end RCST

/-- A generic AST observation record over node type `N` and file identifier type `FileId`.

Provides a uniform interface for span, child-count, leaf-ness, and
loss-aware footprint extraction, decoupled from any concrete representation.
The `footprint` field maps a node to a `Footprint.Footprint FileId`, where
`FileId` identifies the source file. It must return a **complete** footprint
for nodes whose span is fully known and an **incomplete** footprint for nodes
whose content may be missing (ref leaves, dropped subtrees, etc.).
-/
structure ASTObs (N : Type u) (FileId : Type v) [DecidableEq FileId] where
  /-- The source span of a node, if recorded. -/
  nodeSpan    : N → Option Span.Absolute
  /-- The number of children, for internal nodes; `none` for leaves. -/
  childCount  : N → Option Nat
  /-- Whether the node is a concrete leaf (no children in the concrete syntax). -/
  isLeaf      : N → Bool
  /-- Loss-aware footprint: complete when span is fully known,
      partial when content may be missing (ref or dropped). -/
  footprint   : N → Footprint.Footprint FileId

/-- Pre-condition for the tree-level coherence law.

`SourceConsistent source root tree` holds when every leaf of `tree` can be
both erased (the absolute span lies within `root`) and reconstructed (the
absolute span fits `source`).

- **supplied** leaf: `abs.Within root` and `abs.Fits source.len`.
- **ref** leaf: `rel.reconstruct root` succeeds and the resulting span fits `source`.
- **node**: every child satisfies the predicate.

Pass a proof of this to `erase_reconstruct_tree` (from `Silmaril.Formats.RelativeCST.Thms`)
to obtain the full roundtrip guarantee. -/
inductive SourceConsistent {Ann : Type u} {Val : Type v}
    (source : KBytes) (root : Span.Absolute) :
    RCST Ann Val → Prop where
  | supplied {abs : Span.Absolute} {val : Val}
      (h_within : abs.Within root)
      (h_fits   : abs.Fits source.len) :
      SourceConsistent source root (.leaf (.supplied abs val))
  | ref {rel : Span.Relative} {abs : Span.Absolute} {bytes : KBytes}
      (h_abs   : rel.reconstruct root = some abs)
      (h_bytes : source.sliceSpan? abs = some bytes) :
      SourceConsistent source root (.leaf (.ref rel))
  | node {ann : Ann} {span : Span.Absolute} {children : List (RCST Ann Val)}
      (h_children : ∀ c ∈ children, SourceConsistent source root c) :
      SourceConsistent source root (.node ann span children)

end Silmaril.Formats.RelativeCST
