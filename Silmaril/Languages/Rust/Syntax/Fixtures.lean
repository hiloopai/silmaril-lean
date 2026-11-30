module

public import Silmaril.Languages.Rust.Syntax.Defs

/-!
# Rust source AST fixtures

Hand-built syntax for adapter authors, with byte spans for the snippets in
each declaration's documentation.

Check with `lake build --wfail +Silmaril.Languages.Rust.Syntax.Checks`.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Fixtures

local notation "identAt(" lo ", " hi ", " text ")" => Ident.mk ⟨lo, hi⟩ text false
local notation "pathAt(" lo ", " hi ", " text ")" => Expr.path ⟨lo, hi⟩ (identAt(lo, hi, text)) []

/-- `&x` -/
def sharedBorrow : Expr :=
  .borrow ⟨0, 2⟩ .immutable (pathAt(1, 2, "x"))

/-- `&mut *p` -/
def mutableBorrow : Expr :=
  .borrow ⟨0, 7⟩ .mutable (.deref ⟨5, 7⟩ (pathAt(6, 7, "p")))

/-- `x` as a read in expression position. -/
def readLocal : Expr :=
  pathAt(0, 1, "x")

/-- `*p` as a read in expression position. -/
def readDeref : Expr :=
  .deref ⟨0, 2⟩ (pathAt(1, 2, "p"))

/-- `*p = y` -/
def assignDeref : Expr :=
  .assign ⟨0, 6⟩ readDeref (pathAt(5, 6, "y"))

/-- `{ let mut x = 0; let p = &mut x; *p = 1; *p }` -/
def borrowWriteRead : Block :=
  ⟨⟨0, 45⟩,
    [ .letBind ⟨2, 16⟩ ⟨⟨6, 11⟩, identAt(10, 11, "x"), .mutable⟩ none
        (.natLit ⟨14, 15⟩ "0")
    , .letBind ⟨17, 32⟩ ⟨⟨21, 22⟩, identAt(21, 22, "p"), .immutable⟩ none
        (.borrow ⟨25, 31⟩ .mutable (pathAt(30, 31, "x")))
    , .exprSemi ⟨33, 40⟩
        (.assign ⟨33, 39⟩ (.deref ⟨33, 35⟩ (pathAt(34, 35, "p"))) (.natLit ⟨38, 39⟩ "1")) ],
    some (.deref ⟨41, 43⟩ (pathAt(42, 43, "p")))⟩

local notation "callInBlock" => Expr.call ⟨2, 7⟩ (pathAt(2, 4, "id")) [pathAt(5, 6, "x")]

/-- `{ id(x); }` -/
def callStatement : Block :=
  ⟨⟨0, 10⟩, [.exprSemi ⟨2, 8⟩ callInBlock], none⟩

/-- `{ id(x) }` -/
def callTail : Block :=
  ⟨⟨0, 9⟩, [], some callInBlock⟩

/-- `fn id<T>(x: T) -> T { x }` -/
def genericIdentity : FnItem where
  span := ⟨0, 25⟩
  name := identAt(3, 5, "id")
  typeParams := [identAt(6, 7, "T")]
  params := [⟨⟨9, 13⟩, ⟨⟨9, 10⟩, identAt(9, 10, "x"), .immutable⟩,
    .path ⟨12, 13⟩ (identAt(12, 13, "T")) []⟩]
  returnTy := some (.path ⟨18, 19⟩ (identAt(18, 19, "T")) [])
  body := ⟨⟨20, 25⟩, [], some (pathAt(22, 23, "x"))⟩

/-- `(id::<T>)(x,)` -/
def explicitInstantiation : Expr :=
  .call ⟨0, 13⟩
    (.paren ⟨0, 9⟩ (.path ⟨1, 8⟩ (identAt(1, 3, "id"))
      [.path ⟨6, 7⟩ (identAt(6, 7, "T")) []]))
    [pathAt(10, 11, "x")]

end Silmaril.Languages.Rust.Fixtures
