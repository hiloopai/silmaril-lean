module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstModuleParse

/-! # The constant-module parser skeleton, with a body hook

The constant module, for a result type `T` (any `SType`: `i32`, `i64`, `f32` or `f64`) and a
body token window `body`, is
```
type t_0 = fn() -> T;
#[export = "run"]
fn f_0: t_0() -> T {
    body;
}
```
followed by the end of file. Its token kinds are `constModKinds T.name body`.

`parseTokens_constBody`: let `ts` be any token array with these kinds, at any locations.
Production `parseTokens ts` returns `constModuleAst T.full lit`, up to locations, given two
local assumptions about the body:

* **head shape** (`BodyHead body`): `body` is non-empty, and its first token is `-`, `(`,
  `INT`, `FLOAT`, `inf` or `nan`;
* **body parser hypothesis** (`hbe`): wherever in `ts` the window `body` is followed by `;`,
  production `expr ts (n + 4) 0 false`, for every `n`, consumes exactly `body`. It returns an
  expression equal to `lit` up to locations.

`parseTokens_constBody_from` weakens the body parser hypothesis to every fuel `n + 4` with
`d ≤ n`, for a fixed `d ≤ 54`, since the module parse reaches the body with ample fuel.

There are no other assumptions. In particular there are no size or fuel side conditions:
`parseTokens` runs with its own fuel. The type line, header, attribute and field steps are
proved here, not assumed.

Instances:

* `f64` (`FloatModuleParse.Thms`): the body `±mag` discharges both assumptions. The `f64`
  module's parse-back there has no hypotheses.
* Ascribed bodies such as `(±n : i64)` or `(±mag : f32)` fit the head shape. Their body parser
  hypothesis is the separate ascription obligation, not proved here.

This is parsing only: no lowering or elaboration claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The generic composition**: a constant module with any result type and any body window, at
any locations, given the body's head shape and its parser hypothesis. -/
theorem parseTokens_constBody {ts : Array LToken} {st : SType} {body : List Token}
    {lit : Instr Loc} (hhd : BodyHead body)
    (hbe : ∀ n i r, (KL ts).drop i = body ++ .semi :: r →
      ∃ e, frun (Parse.expr ts (n + 4) 0 false) i = .ok ((e, .plain), i + body.length) ∧
        relocInstr Loc.dummy e = lit)
    (h : ts.toList.map (·.tok) = constModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = constModuleAst st.full lit :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.parseTokens_constBody hhd hbe h

/-- **The generic composition, from a minimum fuel**: the same, with the body parser hypothesis
only for `expr` fuel `n + 4` with `d ≤ n`, for some `d ≤ 54`. The module parse reaches the body
with `n = 64 × tokens + 54`. Bodies that nest an expression, such as ascribed literals, need
more than fuel `4`. -/
theorem parseTokens_constBody_from {ts : Array LToken} {st : SType} {body : List Token}
    {lit : Instr Loc} {d : Nat} (hhd : BodyHead body)
    (hbe : ∀ n i r, d ≤ n → (KL ts).drop i = body ++ .semi :: r →
      ∃ e, frun (Parse.expr ts (n + 4) 0 false) i = .ok ((e, .plain), i + body.length) ∧
        relocInstr Loc.dummy e = lit)
    (hd : d ≤ 54) (h : ts.toList.map (·.tok) = constModKinds st.name body) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = constModuleAst st.full lit :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.parseTokens_constBody_from hhd hbe hd h

end Silmaril.Wasm.Wax.Full.Decompile.Param
