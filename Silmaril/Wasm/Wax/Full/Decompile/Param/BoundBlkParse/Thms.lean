module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBlkParse

/-! # The two-parameter `run` module around any body production `stmtList` reads

`BoundBodyParse.parseTokens_boundBody` admits only `;`-terminated statement runs (`StmtSeq`).
That rules out a bare block such as `do T { … };` as the whole function body. This topic lifts
the restriction. It re-proves the same module shell (the type line, export attribute,
`fn f_0: t_0(x_0: T, x_1: T) -> T {`, the body, `}` and end of file) against a `stmtList` result.

* `parseTokens_boundList`: under `BoundListFrom` (production `stmtList` reads the body window at
  every fuel from `d`), `parseTokens` gives `boundModuleAst t ws` up to locations, when
  `d ≤ 64 * ts.size + 60`.
* `parseTokens_boundBlk`: the same under `BoundBlksFrom`, i.e. a `BlkSeq` body of statements and
  block instructions (`StmtBlockParse.stmtList_blk`). This admits `do T { … };` as the body.

The fuel bound is `BoundBodyParse`'s: the body's `stmtList` runs at `64 * ts.size + 61`. Parsing
only, up to locations. `BoundBodyParse` and `StmtBlockParse` are unchanged.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **The module around any `stmtList` body.** -/
theorem parseTokens_boundList {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundListFrom ts body ws d)
    (hd : d ≤ 64 * ts.size + 60) (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.parseTokens_boundList hs hd h

/-- **The module around a `BlkSeq` body**, e.g. a bare `do T { … };`. -/
theorem parseTokens_boundBlk {ts : Array LToken} {t : Silmaril.Wasm.IntType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BoundBlksFrom ts body ws d)
    (hd : d ≤ 64 * ts.size + 60) (h : ts.toList.map (·.tok) = boundModKinds t body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.parseTokens_boundBlk hs hd h

end Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse
