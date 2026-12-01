module

public import Silmaril.Formats.SExp.Concrete.Thms

/-!
# Concrete S-expressions with source spans: checked fixture

A spanned CST modelling the source `(f (x))` with byte offsets, showing the
packed encoding, the round trip, the span projection, and — the point of the
instantiation — that a node's **source span** and its **packed cell span** are
distinct numbers in distinct fields.

Atoms are `String`s; node annotations are `Silmaril.Formats.Span` byte ranges.
-/

@[expose] public section

namespace Silmaril.Formats.SExp.Concrete.Examples

open Silmaril.Formats
open Silmaril.Formats.AnnotatedTree

/-- The CST of `(f (x))`: the outer list spans bytes `0..7`, the inner list
`(x)` spans `3..6`; atoms are leaves. -/
def sample : SpannedSExp String :=
  .node ⟨0, 7⟩ [.token "f", .node ⟨3, 6⟩ [.token "x"]]

/-- The packed pre-order sequence. Each `node` cell carries **both** its source
span (the `Span`) and its cell span (the `Nat` subtree cell count): the outer
node is `Cell.node ⟨0,7⟩ 4`, the inner `Cell.node ⟨3,6⟩ 2`. -/
example : sample.flatten =
    [.node ⟨0, 7⟩ 4, .token "f", .node ⟨3, 6⟩ 2, .token "x"] := rfl

/-- The outer node's cell span is its subtree cell count. -/
example : sample.size = 4 := rfl

/-- **Source span ≠ cell span.** The outer node's source text is `7` bytes wide,
but its subtree occupies only `4` packed cells. -/
example : (⟨0, 7⟩ : Span).stop - (⟨0, 7⟩ : Span).start ≠ sample.size := by decide

/-- The CST round-trips through its packed encoding. -/
example : decode sample.flatten = some sample := SpannedSExp.decode_flatten sample

/-- The annotation projection recovers the source spans in pre-order. -/
example : sample.flatten.filterMap Cell.annotation? = [⟨0, 7⟩, ⟨3, 6⟩] :=
  SpannedSExp.flatten_spans sample

/-- Erasing the source spans and viewing the result as an annotated tree agrees
with erasing the annotation channel (the CST → AST erasure). -/
example : SExp.toNary (SExp.ofSpanned sample) = sample.eraseAnn :=
  SExp.toNary_ofSpanned sample

/-- The erased AST is the plain proper S-expression `(f (x))`. -/
example : SExp.ofSpanned sample =
    SExp.ofList [.atom "f", SExp.ofList [.atom "x"]] := by
  simp [sample, SExp.ofSpanned, NaryTree.eraseAnn, NaryTree.mapAnn, SExp.ofNary]

/-- A dotted S-expression round-trips through its untagged binary view. -/
example : SExp2.ofBinary (SExp2.toBinary (SExp2.cons (.atom "a") .nil)) =
    SExp2.cons (.atom "a") (.nil : SExp2 String) :=
  SExp2.ofBinary_toBinary _

end Silmaril.Formats.SExp.Concrete.Examples
