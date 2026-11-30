module

import Silmaril.Languages.Rust.Syntax.Fixtures
import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

example :
    (match Fixtures.sharedBorrow, Fixtures.mutableBorrow with
    | .borrow _ .immutable (.path _ x []), .borrow _ .mutable (.deref _ (.path _ p [])) =>
      some (x.text, p.text)
    | _, _ => none) = some ("x", "p") := rfl

example :
    (match Fixtures.assignDeref with
    | .assign _ lhs rhs => some (lhs.span, rhs.span)
    | _ => none) = some (⟨0, 2⟩, ⟨5, 6⟩) := rfl

example :
    (Fixtures.borrowWriteRead.stmts.map Stmt.span,
      Fixtures.borrowWriteRead.tail.map Expr.span) =
      ([⟨2, 16⟩, ⟨17, 32⟩, ⟨33, 40⟩], some ⟨41, 43⟩) := rfl

example : Fixtures.callStatement.tail = none ∧ Fixtures.callTail.stmts = [] :=
  ⟨rfl, rfl⟩

example :
    (match Fixtures.genericIdentity with
    | ⟨_, name, [t], [param], some (.path _ result []), body⟩ =>
      match param.ty, body.tail with
      | .path _ input [], some (.path _ tail []) =>
        some (name.text, t.text, input.text, result.text, param.binder.name.text, tail.text)
      | _, _ => none
    | _ => none) = some ("id", "T", "T", "T", "x", "x") := rfl

example :
    (match Fixtures.explicitInstantiation with
    | .call _ (.paren _ (.path _ callee [.path _ typeArg []])) [.path _ arg []] =>
      some (callee.text, typeArg.text, arg.text)
    | _ => none) = some ("id", "T", "x") := rfl

-- Token carrier for the source snippet `(&'a T)`.
private def referenceGroup : TokenTree :=
  .group .paren ⟨0, 1⟩ ⟨6, 7⟩
    [.leaf ⟨1, 2⟩ (.punct '&' .alone), .leaf ⟨2, 3⟩ (.punct '\'' .joint),
      .leaf ⟨3, 4⟩ (.word "a"), .leaf ⟨5, 6⟩ (.word "T")]

example : referenceGroup.span = ⟨0, 7⟩ := rfl

example :
    (match referenceGroup with
    | .group .paren _ _ (.leaf _ (.punct '&' spacing) :: .leaf _ (.punct '\'' quote) :: _) =>
      some (spacing, quote)
    | _ => none) = some (.alone, .joint) := rfl

end Silmaril.Languages.Rust
