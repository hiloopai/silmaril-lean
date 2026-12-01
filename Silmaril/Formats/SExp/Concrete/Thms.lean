module

public import Silmaril.Formats.SExp.Concrete.Defs
import Silmaril.Proofs.Formats.SExp.Concrete.Basic

public section

/-!
# Concrete S-expressions with source spans: relations

Checked relations for the adapters of `Concrete.Defs`:

* `SExp.equivNaryUnit` / `SExp.ofNary_toNary` / `SExp.toNary_ofNary` — proper
  S-expressions are exactly untagged annotated n-ary trees.
* `SExp2.equivBinaryUnit` / `SExp2.ofBinary_toBinary` / `SExp2.toBinary_ofBinary`
  — dotted S-expressions are exactly untagged annotated binary trees over
  option-labelled atoms.
* `SExp.toNary_ofSpanned` — erasing a spanned CST's source spans agrees with
  erasing the annotation channel (CST → AST erasure).
* `SpannedSExp.decode_flatten` / `SpannedSExp.flatten_spans` — instantiating the
  packed pre-order encoding at `Ann = Silmaril.Formats.Span`: a spanned CST
  round-trips, and the annotation projection recovers its source spans. The
  source span (`Span`) and the packed cell span (`Nat`, the subtree cell count)
  are kept in different fields; see `Concrete.Examples`.
-/

namespace Silmaril.Formats

open Silmaril.Formats.AnnotatedTree

universe u

variable {α : Type u}

namespace SExp

theorem ofNary_toNary (e : SExp α) : SExp.ofNary (SExp.toNary e) = e :=
  Proofs.Formats.SExp.Concrete.ofNary_toNary e

theorem toNary_ofNary (t : NaryTree Unit α) : SExp.toNary (SExp.ofNary t) = t :=
  Proofs.Formats.SExp.Concrete.toNary_ofNary t

/-- Proper S-expressions are exactly the untagged annotated n-ary trees. -/
def equivNaryUnit (α : Type u) : SExp α ≃ NaryTree Unit α where
  toFun := SExp.toNary
  invFun := SExp.ofNary
  left_inv := ofNary_toNary
  right_inv := toNary_ofNary

theorem toNary_ofSpanned (t : SpannedSExp α) :
    SExp.toNary (SExp.ofSpanned t) = t.eraseAnn :=
  Proofs.Formats.SExp.Concrete.toNary_ofSpanned t

end SExp

namespace SExp2

theorem ofBinary_toBinary (x : SExp2 α) : SExp2.ofBinary (SExp2.toBinary x) = x :=
  Proofs.Formats.SExp.Concrete.ofBinary_toBinary x

theorem toBinary_ofBinary (t : BinaryTree Unit (Option α)) :
    SExp2.toBinary (SExp2.ofBinary t) = t :=
  Proofs.Formats.SExp.Concrete.toBinary_ofBinary t

/-- Dotted S-expressions are exactly the untagged annotated binary trees over
option-labelled atoms. -/
def equivBinaryUnit (α : Type u) : SExp2 α ≃ BinaryTree Unit (Option α) where
  toFun := SExp2.toBinary
  invFun := SExp2.ofBinary
  left_inv := ofBinary_toBinary
  right_inv := toBinary_ofBinary

end SExp2

namespace SpannedSExp

/-- A spanned CST round-trips through its packed pre-order encoding (at
`Ann = Silmaril.Formats.Span`). -/
theorem decode_flatten (t : SpannedSExp α) : decode t.flatten = some t :=
  AnnotatedTree.decode_flatten t

/-- The packed form's annotation projection recovers the CST's source spans in
pre-order. -/
theorem flatten_spans (t : SpannedSExp α) :
    t.flatten.filterMap Cell.annotation? = t.spans :=
  NaryTree.flatten_filterMap_annotation? t

end SpannedSExp

end Silmaril.Formats
