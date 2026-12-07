module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Defs

/-! # Body interfaces for the two-parameter `run` module

`BoundBodyParse.BoundStmtsFrom` admits only `;`-terminated statement runs (`StmtSeq`). These
interfaces admit more bodies:
* `BoundListFrom`: any body that production `stmtList` reads, at every large enough fuel;
* `BoundBlksFrom`: a `BlkSeq` body, i.e. statements and block instructions such as
  `do T { … };`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse

/-- At every fuel `n ≥ d`, production `stmtList ts (n + 1)` reads the body window (from token
`34`) to statements relocating to `ws`. -/
def BoundListFrom (ts : Array LToken) (body : List Token) (ws : List (Instr Loc)) (d : Nat) :
    Prop :=
  ∀ n, d ≤ n → ∃ es, frun (stmtList ts (n + 1)) 34 = .ok (es, 34 + body.length) ∧
    es.map (relocInstr Loc.dummy) = ws

/-- At every fuel `n ≥ d`, the body window is a `BlkSeq` relocating to `ws`. -/
def BoundBlksFrom (ts : Array LToken) (body : List Token) (ws : List (Instr Loc)) (d : Nat) :
    Prop :=
  ∀ n, d ≤ n → ∃ es bs, BlkSeq ts n 34 es bs (34 + body.length) ∧
    es.map (relocInstr Loc.dummy) = ws

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse
