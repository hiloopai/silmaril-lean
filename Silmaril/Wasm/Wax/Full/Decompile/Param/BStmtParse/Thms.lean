module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtParse

/-! # Syntax-indexed bound bodies parse back

* `bstmts_seq`: any list `ss` of supported statements (`BStmt`) before `}` is a `StmtSeq` at
  every statement fuel `n ≥ bodyFuel ss`, relocating to `ss.map (BStmt.wax t)`.
* `bodyFuel_le`: the compositional fuel bound `bodyFuel ss ≤ 16 * (bodyKinds t ss).length + 18`.
  Each statement's fuel is bounded by its own token count, and the body's fuel is their maximum.
* `parseTokens_bstmts`: the two-parameter `run` module with any supported body parses back to
  `boundModuleAst t (ss.map (BStmt.wax t))`, with no hypotheses beyond the token-shape equality.
  The body's tokens are part of the input, so `bodyFuel ss` always fits the module's statement
  fuel `64 * ts.size + 60`. Operator trees of every size, and so every depth, are supported.

The earlier families are instances: the flat call bodies (`ss = cs.map .call`) and
`let x_2: T = e; return x_2;` (`ss = [.letTree "x_2" e, .retName "x_2"]`).

This is parsing only, at the token level. It makes no claim about name resolution, lowering or a
Wasm round trip.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- A supported body before `}` is a `StmtSeq` at every statement fuel from `bodyFuel ss`. -/
theorem bstmts_seq {ts : Array LToken} {t : Silmaril.Wasm.IntType} (ss : List BStmt) (i n : Nat)
    (r : List Token) (h : (KL ts).drop i = bodyKinds t ss ++ .rbrace :: r) (hn : bodyFuel ss ≤ n) :
    ∃ es, StmtSeq ts n i es (i + (bodyKinds t ss).length) ∧
      es.map (relocInstr Loc.dummy) = ss.map (BStmt.wax t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.bstmts_seq ss i n r h hn

/-- **The compositional fuel bound** of a supported body. -/
theorem bodyFuel_le (t : Silmaril.Wasm.IntType) (ss : List BStmt) :
    bodyFuel ss ≤ 16 * (bodyKinds t ss).length + 18 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.bodyFuel_le t ss

/-- **The two-parameter module with any supported body parses back**, with no hypotheses beyond
the token-shape equality. -/
theorem parseTokens_bstmts {ts : Array LToken} {t : Silmaril.Wasm.IntType} (ss : List BStmt)
    (h : ts.toList.map (·.tok) = boundModKinds t (bodyKinds t ss)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (ss.map (BStmt.wax t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.parseTokens_bstmts ss h

end Silmaril.Wasm.Wax.Full.Decompile.Param
