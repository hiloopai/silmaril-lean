module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs

@[expose] public section

/-! # Structured `i32` bodies with nested value blocks and value `if`s

`STree` is a recursive `i32` expression over the two parameters. Its nodes are:
* a leaf `x_k`;
* an integer operator;
* a value block `do i32 { e }`;
* a value `if` `if c => i32 { a } else { b }`.

They nest arbitrarily, so an `if` may sit inside a block, inside a branch, or as another `if`'s
condition. For one tree there are four views:
* `stTcode e`: the lowered text code, with one `valBlock` per block and one `valIf` per `if`;
* `stCode e`: the Core code it should read back as;
* `stToks e`: its WAT tokens, in identifier form;
* `stLines d e`: the lines Wax's native printer gives it at depth `d`.

`stNest e` is how deeply blocks and `if` branches nest. That is the printer's indentation, and
it alone bounds the width.

`SBalanced` extends `BlockWatParse.Balanced` with `if … else … end` groups. It is the shape of
token run that the production reader's scan (`Source.splitControl`) passes over whole.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding

/-- Structured `i32` expressions with nested value blocks and value `if`s. -/
inductive STree where
  | local (k : Fin 2)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : STree)
  | blk (e : STree)
  | ite (c a b : STree)

/-- The lowered text code. -/
def stTcode : STree → List Target.TInstr
  | .local k => [.localGet (.id (Convert.localName k.val))]
  | .bin o a b => stTcode a ++ stTcode b ++ [.binOp (tnum .i32 o)]
  | .blk e => [valBlock .i32 (stTcode e)]
  | .ite c a b => stTcode c ++ [valIf .i32 (stTcode a) (stTcode b)]

/-- The Core code. -/
def stCode : STree → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k.val⟩]
  | .bin o a b => stCode a ++ stCode b ++ [.intBinOp .i32 o]
  | .blk e => [.block (.value (.num (.int .i32))) (stCode e)]
  | .ite c a b => stCode c ++ [.if_ (.value (.num (.int .i32))) (stCode a) (stCode b)]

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
