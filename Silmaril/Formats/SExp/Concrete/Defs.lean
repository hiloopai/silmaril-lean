module

public import Silmaril.Formats.SExp.Proper
public import Silmaril.Formats.AnnotatedTree.Packed.Thms
public import Silmaril.Formats.Binary.Defs

/-!
# Concrete S-expressions with source spans

Adapters relating the library's S-expression types to the annotated-tree lane,
and a concrete *spanned* syntax tree that carries repository source spans.

* **n-ary** — proper `SExp α` is an untagged annotated n-ary tree
  (`SExp.toNary`/`ofNary`, an equivalence with `NaryTree Unit α`): atoms are token
  leaves, lists are `()`-annotated nodes.
* **binary** — dotted `SExp2 α` is an untagged annotated binary tree
  (`SExp2.toBinary`/`ofBinary`, an equivalence with `BinaryTree Unit (Option α)`),
  reusing `SExp2.equivTreeOption` so that `nil` is the `none` leaf.
* **spanned CST** — `SpannedSExp α := NaryTree Silmaril.Formats.Span α`: the same
  n-ary shape with a **source byte range** (`Silmaril.Formats.Span`, a half-open
  `start..stop`) at every list node. Erasing the spans (`SExp.ofSpanned`) recovers
  the plain `SExp α`; this is the concrete CST → AST erasure.

**Source span vs. cell span.** A node carries two very different numbers once it
is packed: its `Silmaril.Formats.Span` is where the node's *text* sits in the
source (`start`, `stop` byte offsets), whereas the packed `Cell.node _ span`'s
`span : Nat` is the node's *subtree cell count* in the pre-order sequence
(`AnnotatedTree.NaryTree.size`). Instantiating `Packed.flatten` at
`Ann = Silmaril.Formats.Span` keeps both: the annotation channel holds the source
span, the cell field holds the structural span. `Concrete.Examples` exhibits a
node whose source span and cell span differ.

The spans are generic data: this file does not fix a lexer or a byte-offset
convention, only the `Silmaril.Formats.Span` carrier. The merged syntax-relation
lane (`Silmaril.Formats.SyntaxRel`, `#6673`) is not imported here; a byte-level
relation witness remains a later, separate increment.

New definitions (no source).
-/

@[expose] public section

namespace Silmaril.Formats

open Silmaril.Formats.AnnotatedTree

universe u

variable {α : Type u}

/-! ## Proper S-expressions as untagged n-ary trees -/

/-- A proper S-expression as an untagged annotated n-ary tree. -/
def SExp.toNary : SExp α → NaryTree Unit α
  | .atom a => .token a
  | .list _ children => .node () (List.ofFn fun i => (children i).toNary)

/-- An untagged annotated n-ary tree as a proper S-expression. -/
def SExp.ofNary : NaryTree Unit α → SExp α
  | .token a => .atom a
  | .node _ children => SExp.ofList (children.map SExp.ofNary)

/-! ## Dotted S-expressions as untagged binary trees -/

/-- A binary tree with atom leaves as an untagged annotated binary tree. -/
def Tree2.toBinaryTree {β : Type u} : Tree2 β → BinaryTree Unit β
  | .atom v => .token v
  | .cons l r => .node () l.toBinaryTree r.toBinaryTree

/-- An untagged annotated binary tree as a binary tree with atom leaves. -/
def AnnotatedTree.BinaryTree.toTree2 {β : Type u} : BinaryTree Unit β → Tree2 β
  | .token v => .atom v
  | .node _ l r => .cons l.toTree2 r.toTree2

/-- A dotted S-expression as an untagged annotated binary tree, through its
option-labelled binary-tree view (`nil` is the `none` leaf). -/
def SExp2.toBinary (x : SExp2 α) : BinaryTree Unit (Option α) :=
  (SExp2.toTreeOption x).toBinaryTree

/-- An untagged annotated binary tree as a dotted S-expression. -/
def SExp2.ofBinary (t : BinaryTree Unit (Option α)) : SExp2 α :=
  SExp2.ofTreeOption t.toTree2

/-! ## Spanned concrete syntax -/

/-- A concrete S-expression syntax tree carrying a **source byte range**
(`Silmaril.Formats.Span`) at every list node; atoms are leaves. -/
abbrev SpannedSExp (α : Type u) := NaryTree Span α

/-- Erase the source spans of a spanned CST, recovering the plain proper
S-expression: the concrete CST → AST erasure. -/
def SExp.ofSpanned (t : SpannedSExp α) : SExp α := SExp.ofNary t.eraseAnn

/-- The source spans of a spanned CST in pre-order (the span projection). -/
def SpannedSExp.spans (t : SpannedSExp α) : List Span := t.annotations

end Silmaril.Formats
