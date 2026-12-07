module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs

@[expose] public section

/-! # Nested typed value blocks in Wax's native WAT printer

Wax's printer `Wat.instrLines d` lays out an unlabelled value block as the filled head
`block (result T)` at depth `d`, the body's lines at depth `d + 1`, then `end` at depth `d`.
`NestAt words d i ls ts` and `NestList words d is ls ts` describe bodies built from flat
instructions (`FlatAt`, with words `words i`) and such blocks, nested to any depth. For each,
`ls` is the lines and `ts` the WAT tokens:
* a flat instruction is one line, its words joined by spaces, and its tokens are the lexer's
  atoms for those words (`wordAtoms`). It must not lex as a control keyword (`hc`), and its
  first word must not start with `$` (`hs`);
* a value block `valBlock t body` is the line `block (result T)`, the body's lines and `end`.
  Its tokens are `block`, the list `(result T)`, the body's tokens and `end`. The head line
  must fit the margin at its indentation (`hw`).

The relation only fixes the lines and tokens; it is not a lexer statement. `NestWatLines.Thms`
proves the printer emits exactly these lines, and that the tokens meet the block reader's
premises in `BlockWatParse.Thms`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The unlabelled value block with result type `t`. -/
abbrev valBlock (t : Silmaril.Wasm.IntType) (body : List Target.TInstr) : Target.TInstr :=
  .block none (some (.valType (tval t))) body

/-- The head line of a value block. -/
def blockText : Silmaril.Wasm.IntType → String
  | .i32 => "block (result i32)"
  | .i64 => "block (result i64)"

/-- The lexer's atoms for a run of words. -/
def wordAtoms (ws : List String) : List SExp := ws.map fun w => .atom (classify w.toList)

mutual

/-- One instruction of a nested body, with its lines and tokens. -/
inductive NestAt (words : Target.TInstr → List String) :
    Nat → Target.TInstr → List Wat.Line → List SExp → Prop
  | flat {d : Nat} {i : Target.TInstr} (h : FlatAt d i (words i))
      (hc : ∀ w ∈ words i, controlAtom (.atom (classify w.toList)) = false)
      (hs : ∀ w ∈ (words i).head?, w.toList.head? ≠ some '$') :
      NestAt words d i [⟨d, flatText (words i)⟩] (wordAtoms (words i))
  | block {d : Nat} (t : Silmaril.Wasm.IntType) {body : List Target.TInstr}
      {ls : List Wat.Line} {ts : List SExp} (hw : 2 * d + 18 ≤ Wat.margin)
      (hb : NestList words (d + 1) body ls ts) :
      NestAt words d (valBlock t body) (⟨d, blockText t⟩ :: ls ++ [⟨d, "end"⟩])
        (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
          (ts ++ [.atom (.sym "end")]))

/-- A nested body, with its lines and tokens. -/
inductive NestList (words : Target.TInstr → List String) :
    Nat → List Target.TInstr → List Wat.Line → List SExp → Prop
  | nil {d : Nat} : NestList words d [] [] []
  | cons {d : Nat} {i : Target.TInstr} {is : List Target.TInstr} {l ls : List Wat.Line}
      {t ts : List SExp} (hi : NestAt words d i l t) (his : NestList words d is ls ts) :
      NestList words d (i :: is) (l ++ ls) (t ++ ts)

end

/-! ## The representative

The body Wax prints for `x_0 + do i32 { x_1 * x_0 }`: `local.get $x_0`, a value block over
the operator tree `x_1 * x_0`, then `i32.add`. -/

/-- The block's operator tree, `x_1 * x_0`. -/
def nestRepInner : OpTree := .bin .mul (.param 1) (.param 0)

/-- The representative body. -/
def nestRepBody : List Target.TInstr :=
  (OpTree.param 0).tcode .i32 ++ [valBlock .i32 (nestRepInner.tcode .i32)] ++
    [.binOp (tnum .i32 .add)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
