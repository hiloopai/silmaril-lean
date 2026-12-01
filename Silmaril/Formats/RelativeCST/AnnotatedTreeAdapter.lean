module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Formats.AnnotatedTree.Defs

/-! # AnnotatedTree ↔ RCST adapter

This module bridges `NaryTree Ann Tok` from `Silmaril.Formats.AnnotatedTree`
with the `RCST Ann Val` relative-CST type.

## Why a typed seam is necessary

An `NaryTree` does not carry source-span information: tokens are abstract
values, nodes have no attached position, and the same token value can appear
at multiple distinct positions. A direct map `Tok → Span.Absolute` would give
the same span to all occurrences of an equal token, which is wrong for CSTs
where identical sub-tokens at different positions have different locations.

## Occurrence-keyed (path-based) adapter

`SpannedNaryTree` pairs the tree with two functions keyed by **tree paths**
(lists of child indices from the root), not token values:

- `tokSpanAt  : List Nat → Tok → Span.Absolute` — the absolute span of the
  token at a given path in the tree; called at each leaf position, so equal
  tokens at different paths receive distinct spans.
- `nodeSpanAt : List Nat → Ann → Span.Absolute` — the span of the annotated
  node at a given path.

Paths grow by appending the child index at each `node` step, so
`path ++ [i]` is the path to the `i`-th child of the node at `path`.

## Roundtrip

`toNaryTree? (ofSpannedNaryTree t) = some t.tree` holds because:
- every leaf in the result is `supplied` (not `ref`), and
- the token value is preserved by construction.

The function `toNaryTree?` returns `none` for a tree containing any `ref`
leaf. Callers must `reconstruct` before converting back; this function does
**not** invent placeholder values for unresolved references.

## Follow-up

Deriving `nodeSpanAt` from child spans via `FileSpan.hull` (and proving it
agrees with the hull of reconstructed children) is deferred until the
JSON-lane parser (#6670) exposes incremental span computation. -/

@[expose] public section

namespace Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter

open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.RelativeCST

universe u v

/-- Companion data pairing an `NaryTree` with **path-keyed** span functions.
Using paths (child-index lists from the root) rather than token values ensures
that equal tokens at different positions receive distinct spans. -/
structure SpannedNaryTree (Ann : Type u) (Tok : Type v) where
  tree       : NaryTree Ann Tok
  /-- Span of the token at path `path` from the root. -/
  tokSpanAt  : List Nat → Tok → Span.Absolute
  /-- Span of the annotated node at path `path` from the root. -/
  nodeSpanAt : List Nat → Ann → Span.Absolute

variable {Ann : Type u} {Tok : Type v}

-- Mutual helpers for ofSpannedNaryTree.  go converts a single node at the
-- given path; goChildren converts a list of children, threading the child
-- index starting from i.  Using an explicit child-index accumulator rather
-- than List.mapIdx gives a simpler induction principle for the roundtrip proof.
-- go and goChildren are internal helpers but must be non-private in @[expose] public section
-- because ofSpannedNaryTree (a public def) calls go directly.
mutual
  def go (t : SpannedNaryTree Ann Tok) (path : List Nat) : NaryTree Ann Tok → RCST Ann Tok
    | .token v   => .leaf (.supplied (t.tokSpanAt path v) v)
    | .node a cs => .node a (t.nodeSpanAt path a) (goChildren t path 0 cs)

  def goChildren (t : SpannedNaryTree Ann Tok) (path : List Nat) (i : Nat) :
      List (NaryTree Ann Tok) → List (RCST Ann Tok)
    | []      => []
    | c :: cs => go t (path ++ [i]) c :: goChildren t path (i + 1) cs
end

/-- Convert a spanned N-ary tree into an `RCST`. Token leaves at path `path`
become `supplied` leaves with the span `tokSpanAt path tok`; annotated nodes
gain the span `nodeSpanAt path ann`. Every `supplied` leaf carries the token
value and its occurrence-specific span. -/
def ofSpannedNaryTree (t : SpannedNaryTree Ann Tok) : RCST Ann Tok :=
  go t [] t.tree

/-- Strip an RCST back to an `NaryTree`, returning `none` if any `ref` leaf is
encountered. Callers must `reconstruct` before converting back; this function
does **not** invent placeholder values for unresolved references. -/
def toNaryTree? : RCST Ann Tok → Option (NaryTree Ann Tok)
  | .leaf (.supplied _ v) => some (.token v)
  | .leaf (.ref _)        => none
  | .node a _ cs          => cs.mapM toNaryTree? >>= fun cs' => return .node a cs'

-- Roundtrip lemmas for go/goChildren, proved by mutual structural induction.
-- go_round and goChildren_round are non-private because ofSpannedNaryTree_toNaryTree?
-- (a public theorem in @[expose] public section) calls go_round directly.
mutual
  theorem go_round (t : SpannedNaryTree Ann Tok) (path : List Nat) :
      ∀ tree : NaryTree Ann Tok, toNaryTree? (go t path tree) = some tree
    | .token _ => by simp [go, toNaryTree?]
    | .node a cs => by
        simp only [go, toNaryTree?, goChildren_round t path 0 cs]
        rfl

  theorem goChildren_round (t : SpannedNaryTree Ann Tok) (path : List Nat) (i : Nat) :
      ∀ cs : List (NaryTree Ann Tok),
        (goChildren t path i cs).mapM toNaryTree? = some cs
    | []      => rfl
    | c :: cs => by
        simp only [goChildren, List.mapM_cons,
                   go_round t (path ++ [i]) c,
                   goChildren_round t path (i + 1) cs]
        rfl
end

/-- Converting a spanned tree and then stripping spans recovers the original tree.
Every leaf produced by `ofSpannedNaryTree` is `supplied`, so `toNaryTree?` always
succeeds. -/
theorem ofSpannedNaryTree_toNaryTree? (t : SpannedNaryTree Ann Tok) :
    toNaryTree? (ofSpannedNaryTree t) = some t.tree :=
  go_round t [] t.tree

end Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter
