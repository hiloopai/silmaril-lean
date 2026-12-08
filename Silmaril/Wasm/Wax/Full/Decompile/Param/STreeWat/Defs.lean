module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs

@[expose] public section

/-! # The WAT-side views of a structured `i32` body

The model `STree`, with its lowered code `stTcode` and Core code `stCode`, lives in the shared,
language-neutral `Param/STree/Defs`. This module adds only the WAT-side views:
* `stToks e`: its WAT tokens, in identifier form;
* `stLines d e`: the lines Wax's native printer gives it at depth `d`.

`stNest e` is how deeply blocks and `if` branches nest, which is the printer's indentation. A
bound on it is a sufficient width condition for the printer's lines to fit the margin. It is not
a reader or fuel bound.

`SBalanced` extends `BlockWatParse.Balanced` with `if … else … end` groups. It is the shape of
token run that the production reader's scan (`Source.splitControl`) passes over whole.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding

/-- The WAT tokens, in identifier form. -/
def stToks : STree → List SExp
  | .local k => [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))]
  | .bin o a b => stToks a ++ stToks b ++ [.atom (.sym (opKeyword .i32 o))]
  | .blk e => .atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
      (stToks e ++ [.atom (.sym "end")])
  | .ite c a b => stToks c ++ (.atom (.sym "if") ::
      listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
        (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")])))

/-- The printer's lines at depth `d`. -/
def stLines (d : Nat) : STree → List Wat.Line
  | .local k => [⟨d, flatText (straightWords (.localGet (.id (Convert.localName k.val))))⟩]
  | .bin o a b => stLines d a ++ stLines d b ++
      [⟨d, flatText (straightWords (.binOp (tnum .i32 o)))⟩]
  | .blk e => ⟨d, blockText .i32⟩ :: (stLines (d + 1) e ++ [⟨d, "end"⟩])
  | .ite c a b => stLines d c ++ (⟨d, ifText .i32⟩ ::
      (stLines (d + 1) a ++ (⟨d, "else"⟩ :: stLines (d + 1) b) ++ [⟨d, "end"⟩]))

/-- How deeply blocks and `if` branches nest. -/
def stNest : STree → Nat
  | .local _ => 0
  | .bin _ a b => max (stNest a) (stNest b)
  | .blk e => stNest e + 1
  | .ite c a b => max (stNest c) (max (stNest a) (stNest b) + 1)

/-- Token runs that `Source.splitControl` passes over whole: non-control tokens, `block`/`loop`
groups, and `if … else … end` groups. -/
inductive SBalanced : List SExp → Prop where
  | nil : SBalanced []
  | tok {x : SExp} {xs : List SExp} (hx : controlAtom x = false) (h : SBalanced xs) :
      SBalanced (x :: xs)
  | group {kw : String} {inner xs : List SExp} (hkw : kw = "block" ∨ kw = "loop")
      (hi : SBalanced inner) (h : SBalanced xs) :
      SBalanced (.atom (.sym kw) :: inner ++ .atom (.sym "end") :: xs)
  | ifg {th el xs : List SExp} (ht : SBalanced th) (he : SBalanced el) (h : SBalanced xs) :
      SBalanced (.atom (.sym "if") :: th ++ .atom (.sym "else") :: el ++ .atom (.sym "end") :: xs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
