module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLines

/-! # Nested typed value blocks in Wax's native WAT printer

These are the printer and token facts for bodies of flat instructions and unlabelled integer
value blocks, nested to any depth (`NestAt`, `NestList`). There is no lexer, module layout,
elaboration or lowering claim.

**Lines** (`instrLines_nest`, `instrsLines_nest`, `renderInstrs_nest`). Production
`Wat.instrLines` and `Wat.instrsLines` return exactly the relation's lines. A value block's head
`block (result T)` stays on one line under the relation's width condition.

**Composition** (`nestList_append`, `nestList_flat`, `nestList_optree`). Nested bodies
concatenate. Any flat body is one, given its instructions are `FlatAt`, no word lexes as a
control keyword, and no instruction's first word starts with `$`. Operator-tree code is one at
depth up to `23`.

**Tokens meet the block reader's premises** (`balanced_nestList`, `nestList_headAtom`,
`nestList_noId`). The tokens are `Balanced`, start with an atom when non-empty, and never start
with an `$id`, so a block's `end` cannot claim a following instruction as its label.
`exprFuel_nestBlock` therefore needs only the body's own read and the suffix condition on what
follows the block.

**The representative** (`nestList_rep`, `instrsLines_rep`). The body Wax prints for
`x_0 + do i32 { x_1 * x_0 }` is a nested body at depth `1`, so the printer returns its lines.
The literal text and its read-back are `#guard`s in `NestWatLines.Tests`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-! ## Lines -/

/-- **One instruction's lines.** -/
theorem instrLines_nest {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : NestAt words d i ls ts) :
    Wat.instrLines d i = .ok ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.instrLines_nest h

/-- **A body's lines.** -/
theorem instrsLines_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : Wat.instrsLines d is = .ok ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.instrsLines_nest h

/-- **A body's text**: each line rendered and ended by a newline. -/
theorem renderInstrs_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) :
    Wat.renderInstrs is d = .ok (String.join (ls.map fun l => l.render ++ "\n")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.renderInstrs_nest h

/-! ## Composition -/

/-- Nested bodies concatenate. -/
theorem nestList_append {words : Target.TInstr → List String} {d : Nat}
    {a b : List Target.TInstr} {la lb : List Wat.Line} {ta tb : List SExp}
    (ha : NestList words d a la ta) (hb : NestList words d b lb tb) :
    NestList words d (a ++ b) (la ++ lb) (ta ++ tb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_append ha hb

/-- A flat body is a nested body, one line per instruction. -/
theorem nestList_flat (words : Target.TInstr → List String) (d : Nat) (is : List Target.TInstr)
    (hf : ∀ i ∈ is, FlatAt d i (words i))
    (hc : ∀ i ∈ is, ∀ w ∈ words i, controlAtom (.atom (classify w.toList)) = false)
    (hs : ∀ i ∈ is, ∀ w ∈ (words i).head?, w.toList.head? ≠ some '$') :
    NestList words d is (is.map fun i => ⟨d, flatText (words i)⟩) (flatAtoms words is) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_flat words d is hf hc hs

/-- Operator-tree code is a nested body at any depth up to `23`. -/
theorem nestList_optree (d : Nat) (hd : d ≤ 23) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    NestList straightWords d (e.tcode t)
      ((e.tcode t).map fun i => ⟨d, flatText (straightWords i)⟩)
      (flatAtoms straightWords (e.tcode t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_optree d hd t e

/-! ## Tokens and the block reader -/

/-- The tokens are balanced. -/
theorem balanced_nestList {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : Balanced ts :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.balanced_nestList h

/-- The tokens start with an atom, when there are any. -/
theorem nestList_headAtom {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : ∀ x ∈ ts.head?, ∃ a, x = .atom a :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_headAtom h

/-- The tokens, then a suffix that does not start with an `$id`, do not start with one. -/
theorem nestList_noId {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) {rest : List SExp}
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail) :
    ∀ n tail, ts ++ rest ≠ .atom (.id n) :: tail :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_noId h hrest

/-- **The reader step on a printed value block.** `exprFuel_block`, with its token premises
discharged by the layout. -/
theorem exprFuel_nestBlock {words : Target.TInstr → List String} {d : Nat}
    {body : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words (d + 1) body ls ts) (I : IdCtx) (t : Silmaril.Wasm.IntType)
    (code : List Silmaril.Wasm.Instr) (rest : List SExp) (f : Nat)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } ts).map Subtype.val =
      some code) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (ts ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .block (.value (.num (.int t))) code :: r.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.exprFuel_nestBlock h I t code rest f hrest
    hbody

/-! ## The representative -/

/-- The representative's lines (computed from its words). -/
def nestRepLines : List Wat.Line :=
  ((OpTree.param 0).tcode .i32).map (fun i => ⟨1, flatText (straightWords i)⟩) ++
    (⟨1, blockText .i32⟩ :: (nestRepInner.tcode .i32).map
      (fun i => ⟨2, flatText (straightWords i)⟩) ++ [⟨1, "end"⟩]) ++
    [⟨1, flatText (straightWords (.binOp (tnum .i32 .add)))⟩]

/-- The representative's tokens. -/
def nestRepToks : List SExp :=
  flatAtoms straightWords ((OpTree.param 0).tcode .i32) ++
    (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
      (flatAtoms straightWords (nestRepInner.tcode .i32) ++ [.atom (.sym "end")])) ++
    wordAtoms (straightWords (.binOp (tnum .i32 .add)))

/-- **The representative is a nested body** at depth `1`. -/
theorem nestList_rep : NestList straightWords 1 nestRepBody nestRepLines nestRepToks :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLines.nestList_rep

/-- **The printer's lines for the representative.** -/
theorem instrsLines_rep : Wat.instrsLines 1 nestRepBody = .ok nestRepLines :=
  instrsLines_nest nestList_rep

end Silmaril.Wasm.Wax.Full.Decompile.Param
