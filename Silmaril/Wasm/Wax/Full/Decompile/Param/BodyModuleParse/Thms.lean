module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyModuleParse

/-! # The braced function body and its module, around a general statement run

* `definition_body`: production `definition` reads `fn`, any non-exact `funDecl` header, `{`, a
  whole `StmtSeq` and `}`. The body is exactly the run's statements.
* `parseTokens_stmtBody`: the exported `run` function module (`stmtModKinds T body`) parses back
  to `bodyModuleAst T ws`, up to locations. It needs one assumption, `BodyStmtsFrom`: at every
  statement fuel `n ≥ d`, the body window is a `StmtSeq` whose statements relocate to `ws`. The
  minimum `d` may grow with the input, up to `64 * ts.size + 60`: that is the statement fuel at which
  the module parse reaches the body, so bodies whose cursors need size-dependent fuel (such as
  operator trees) fit. The type line, export attribute, header, braces and end of file are
  proved, not assumed. This generalizes the constant module (`constModuleAst T lit = bodyModuleAst T [lit]`) from one body
  expression to any statement run.
* `parseTokens_callBody`: the supported flat call family, with no further hypotheses. The body
  is any list of `CallSpec` statements `f(x, …); g(y, …); …` (`callStmtKinds cs`, possibly
  empty): a named callee applied to identifier arguments, without nesting. It is composed from
  `ArgListParse.expr_call_idents` through `StmtListParse`.

This is parsing only, at the token level. It makes no claim about lexing, lowering, elaboration
or a Wasm round trip.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

theorem constModuleAst_eq_bodyModuleAst (wt : ValType) (lit : Instr Loc) :
    constModuleAst wt lit = bodyModuleAst wt [lit] := rfl

/-- **Definition**: `fn`, any non-exact `funDecl` header, then a braced `StmtSeq` body. -/
theorem definition_body {ts : Array LToken} {i b j n s ds : Nat}
    {attrs : List Attribute} {name : Ident} {typ : Option Ident} {sign : Option FuncType}
    {es : List (Instr Loc)} {r₀ r₁ r : List Token} (h₀ : (KL ts).drop i = .fn :: r₀)
    (hds : frun (startPos ts) i = .ok (ds, i))
    (hfd : frun (funDecl ts ds) (i + 1) = .ok ((name, typ, sign, false), b))
    (hb : (KL ts).drop b = .lbrace :: r₁) (hs : StmtSeq ts n (b + 1) es j)
    (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ sp, frun (definition ts (n + 2) s attrs) i =
      .ok (⟨.func name typ sign (none, es) attrs, sp⟩, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.frun_definition_body h₀ hds hfd hb hs hr

/-- **The `run` module with a statement body parses back, up to locations.** -/
theorem parseTokens_stmtBody {ts : Array LToken} {st : SType} {body : List Token}
    {ws : List (Instr Loc)} {d : Nat} (hs : BodyStmtsFrom ts body ws d) (hd : d ≤ 64 * ts.size + 60)
    (h : ts.toList.map (·.tok) = stmtModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = bodyModuleAst st.full ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.parseTokens_stmtBody hs hd h

/-- **Flat call-statement bodies**: any list of `CallSpec` statements `f(x, …); …` parses back.
Each statement is a named callee applied to a non-empty list of identifier arguments, without
nesting. This is the supported flat call family, not all calls. -/
theorem parseTokens_callBody {ts : Array LToken} {st : SType} (cs : List CallSpec)
    (h : ts.toList.map (·.tok) = stmtModKinds st.name (callStmtKinds cs)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (cs.map callWax) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.parseTokens_callBody cs h

end Silmaril.Wasm.Wax.Full.Decompile.Param
