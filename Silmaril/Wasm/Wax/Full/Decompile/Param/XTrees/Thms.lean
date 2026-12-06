module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTrees

@[expose] public section

/-! # The production decompiler on modules combining direct calls with `local.tee`/`local.set`

`decompile_xtreesModL` covers every list `fs` of (export name, `XFnL`) entries. Each function
has:
* a single-result numeric signature;
* declared numeric locals;
* write statements `(k, e)` (`local.set k`);
* a value tree.

Its trees may nest `local.tee`, direct calls to any function of the module (including itself),
operators, comparisons, integer unary operators (`.iun`, under the Wasm guard `o.valid t`),
type-changing numeric conversions (`.cvt c`, from `c.source` to `c.target`), `select`, `block`
and `if`, in any combination. Production
`Convert.decompile` of `xtreesModL fs` returns `xtreesAstL fs`, and `xtreesModL_valid` gives
`ModuleValid`.

The hypotheses are decidable data conditions:
* fewer than `2 ^ 32` functions;
* distinct export names;
* `xlocalsBoundedL`;
* `xtypesOkL`: every written local exists with the tree's type, every call's operands have
  exactly its callee's parameter types, and every value has the result type.

Nothing about production's output or success is assumed.

`reifiesW_callSig` is the call step. Given a function-table entry `sigDef s` and write-tracking
operands of types `s.1`, a call is `ReifiesW` with result `s.2` and the operands' writes in order.
Its hypotheses are only the table entry and the operand types. Each operand's own `ReifiesW`
supplies its conversion, so conversion success is not assumed.

**What is claimed.** These are structural facts about production validation, the typed fold
and conversion:
* production validation records writes in operand order, through calls too. A block or `if`
  body's writes are checked with `localsOk` and not recorded outward;
* a call converts by production's general cut over its operands;
* a `tee` is never hoisted;
* an integer unary operator takes production's hazard cut (`reifiesW_iunop`). A foldable operand,
  including the `i64.extend32_s` double cast, is hoisted ahead of the enclosing statement;
* a conversion takes the same cut (`reifiesW_cvt`). Its expression `cvtWax` reuses production's
  `Convert.convert` table, which is not checked independently here.

There is no semantic preservation and no text or byte round trip. Writes go only to locals that
are already initialized. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full

/-- **A direct call on write-tracking operands, at a numeric signature**: the call step of the
profile, under the function-table entry and the operand types only. -/
theorem reifiesW_callSig (C : Context) (f : Silmaril.Wasm.FuncIdx) (s : NumSig)
    (hf : C.funcs[f.toNat]? = some (sigDef s)) (as : List (ReifiedW C))
    (hnt : as.map (·.nt) = s.1) :
    ReifiesW C (as.flatMap (·.code) ++ [.call f]) s.2 (as.flatMap (·.ws))
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedW.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedW.convs as)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesP.reifiesW_callSig C f s hf as hnt

/-- **The production decompiler on every module of call-and-write trees**: `Convert.decompile`
returns the explicit AST `xtreesAstL fs`. -/
theorem decompile_xtreesModL (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true) :
    Convert.decompile (xtreesModL fs) = .ok (xtreesAstL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreesP.decompile_xtrees fs hlen hnd hb htys

/-- **The module of call-and-write trees is valid** under the same hypotheses. -/
theorem xtreesModL_valid (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true) :
    ModuleValid (xtreesModL fs) :=
  validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.XTreesP.validate_xtrees fs hlen hnd hb htys)

/-! ## Kernel-checked instances -/

/-- Three functions:
* `g : (i32, i32) → i32` is `x_0 + x_1`;
* `a : (i32) → i32`, with locals `x_1, x_2 : i32`, is
  `x_1 = f_0(tee x_2 = x_0, 1); f_0(tee x_0 = x_1, x_2)`. The call operands write locals,
  inside a write statement and in the value;
* `c : (i32) → i32`, with local `x_1 : i32`, is `do i32 { f_2(tee x_1 = x_0) } + x_1`. This is a
  recursive call inside a block, whose body's write is checked by `localsOk` and not recorded
  for the block. -/
def callTeeFns : List (String × XFnL) :=
  [("g", ⟨([.int .i32, .int .i32], .int .i32), [], [], .bin .i32 .add (.local 0) (.local 1)⟩),
   ("a", ⟨([.int .i32], .int .i32), [.int .i32, .int .i32],
     [(1, .call 0 [.tee 2 (.local 0), .int .i32 1])],
     .call 0 [.tee 0 (.local 1), .local 2]⟩),
   ("c", ⟨([.int .i32], .int .i32), [.int .i32], [],
     .bin .i32 .add (.block (.int .i32) (.call 2 [.tee 1 (.local 0)])) (.local 1)⟩)]

/-- **Kernel-checked witness: calls with nested `tee` and `set`**, through production
`Convert.decompile` and `ModuleValid`. -/
theorem decompile_callTees :
    Convert.decompile (xtreesModL callTeeFns) = .ok (xtreesAstL callTeeFns) ∧
      ModuleValid (xtreesModL callTeeFns) :=
  ⟨decompile_xtreesModL callTeeFns (by decide) (by decide) (by decide) (by decide),
    xtreesModL_valid callTeeFns (by decide) (by decide) (by decide) (by decide)⟩

/-- `x_k` as a Wax expression. -/
def xx (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- `f_j(args)` as a Wax expression. -/
def xcall (j : Nat) (args : List (Instr Loc)) : Instr Loc :=
  Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) args)

/-- The statements of the three functions, spelled out. -/
theorem callTeeFns_stmts :
    (callTeeFns.map fun p => p.2.toB.stmts) =
      [[binBody .add (xx 0) (xx 1)],
       [setWax 1 (xcall 0 [teeWax 2 (xx 0), litWax .i32 1]),
        xcall 0 [teeWax 0 (xx 1), xx 2]],
       [binBody .add (Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩
          (Convert.L [xcall 2 [teeWax 1 (xx 0)]]))) (xx 1)]] := by
  rfl

/-! ## Kernel-checked instances: integer unary operators in writing operands -/

/-- Three functions with integer unary operators inside writes:
* `g : (i32, i32) → i32` is `x_0 + x_1`;
* `a : (i64) → i64`, with local `x_1 : i64`, writes `x_1 = clz(extend32_s(x_0))`. The double cast
  is hoisted ahead of the write. It returns `(tee x_1 = x_0).popcnt()`, whose `tee` operand stays
  inline;
* `c : (i32) → i32`, with local `x_1 : i32`, writes `x_1 = ctz(f_0(tee x_1 = x_0, 3))` and
  returns `x_1`. The call operand is not foldable, so it stays inline. -/
def unaryFns : List (String × XFnL) :=
  [("g", ⟨([.int .i32, .int .i32], .int .i32), [], [], .bin .i32 .add (.local 0) (.local 1)⟩),
   ("a", ⟨([.int .i64], .int .i64), [.int .i64],
     [(1, .iun .i64 .clz (.iun .i64 (.extend .i32) (.local 0)))],
     .iun .i64 .popcnt (.tee 1 (.local 0))⟩),
   ("c", ⟨([.int .i32], .int .i32), [.int .i32],
     [(1, .iun .i32 .ctz (.call 0 [.tee 1 (.local 0), .int .i32 3]))],
     .local 1⟩)]

/-- **Kernel-checked witness: integer unary operators in writing operands**, through production
`Convert.decompile` and `ModuleValid`, together with the earlier `callTeeFns` witness. -/
theorem decompile_unary :
    (Convert.decompile (xtreesModL unaryFns) = .ok (xtreesAstL unaryFns) ∧
      ModuleValid (xtreesModL unaryFns)) ∧
    (Convert.decompile (xtreesModL callTeeFns) = .ok (xtreesAstL callTeeFns) ∧
      ModuleValid (xtreesModL callTeeFns)) :=
  ⟨⟨decompile_xtreesModL unaryFns (by decide) (by decide) (by decide) (by decide),
    xtreesModL_valid unaryFns (by decide) (by decide) (by decide) (by decide)⟩,
   decompile_callTees⟩

/-- The statements of the three functions, spelled out. The hoisted double cast
`(x_0 as i32) as i64_s` comes before the write `x_1 = _.clz()`. -/
theorem unaryFns_stmts :
    (unaryFns.map fun p => p.2.toB.stmts) =
      [[binBody .add (xx 0) (xx 1)],
       [iunopWax (.extend .i32) (xx 0), setWax 1 (iunopWax .clz Convert.hole),
        iunopWax .popcnt (teeWax 1 (xx 0))],
       [setWax 1 (iunopWax .ctz (xcall 0 [teeWax 1 (xx 0), litWax .i32 3])), xx 1]] := by
  rfl

/-! ## Kernel-checked instances: type-changing conversions with local writes -/

/-- One function `a : (i64) → i32`, with locals `x_1 : i32` and `x_2 : i64`:
* the write `x_2 = (tee x_1 = x_0 as i32) as i64_s` changes type twice (`i64 → i32 → i64`) and
  writes `x_1` inside the operand. The `tee` is not foldable, so nothing is hoisted;
* the write `x_1 = (5 as i64_s) as i32` cascades. The literal is hoisted, then the foldable cast
  `_ as i64_s`, and the write is `x_1 = _ as i32`;
* the value is `x_2.clz() as i32`. The method result is not foldable, so it stays inline. -/
def convFns : List (String × XFnL) :=
  [("a", ⟨([.int .i64], .int .i32), [.int .i32, .int .i64],
     [(2, .cvt (.extend .signed) (.tee 1 (.cvt .wrap (.local 0)))),
      (1, .cvt .wrap (.cvt (.extend .signed) (.int .i32 5)))],
     .cvt .wrap (.iun .i64 .clz (.local 2))⟩)]

/-- **Kernel-checked witness: type-changing conversions with local writes**, through production
`Convert.decompile` and `ModuleValid`, together with the earlier `unaryFns` and `callTeeFns`
witnesses. -/
theorem decompile_conv :
    (Convert.decompile (xtreesModL convFns) = .ok (xtreesAstL convFns) ∧
      ModuleValid (xtreesModL convFns)) ∧
    ((Convert.decompile (xtreesModL unaryFns) = .ok (xtreesAstL unaryFns) ∧
      ModuleValid (xtreesModL unaryFns)) ∧
    (Convert.decompile (xtreesModL callTeeFns) = .ok (xtreesAstL callTeeFns) ∧
      ModuleValid (xtreesModL callTeeFns))) :=
  ⟨⟨decompile_xtreesModL convFns (by decide) (by decide) (by decide) (by decide),
    xtreesModL_valid convFns (by decide) (by decide) (by decide) (by decide)⟩,
   decompile_unary⟩

/-- The statements of `convFns`, spelled out with concrete casts. -/
theorem convFns_stmts :
    (convFns.map fun p => p.2.toB.stmts) =
      [[setWax 2 (Convert.mk (.cast (teeWax 1 (Convert.mk (.cast (xx 0) (.valtype .i32))))
          (.signedtype .i64 .signed false))),
        litWax .i32 5, Convert.mk (.cast Convert.hole (.signedtype .i64 .signed false)),
        setWax 1 (Convert.mk (.cast Convert.hole (.valtype .i32))),
        Convert.mk (.cast (Convert.method "clz" (xx 2) []) (.valtype .i32))]] := by
  rfl

/-- A write whose conversion gets an operand of the wrong type: `x_1 = i32.wrap_i64 x_0`, with
`x_0 : i32`. -/
def convBadFns : List (String × XFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32], [(1, .cvt .wrap (.local 0))], .local 0⟩)]

/-- **Mismatch rejection.** `convBadFns` fails the typing condition `xtypesOkL`. In any context
whose local 0 is an initialized `i32`, which includes production's body context for it,
production validation of that write's tree fails whatever follows it. -/
theorem convBad_rejected :
    xtypesOkL convBadFns = false ∧
      ∀ (C : Context), C.locals[0]? = some ⟨.set, Ty.num (.int .i32)⟩ →
        ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
          checkSeq atomC tyOkC C S false g ((XTree.cvt .wrap (.local 0)).code ++ rest) = none := by
  refine ⟨by decide, fun C h S g rest => ?_⟩
  have := checkSeq_cvt_mismatch .wrap (nt := .int .i32) (by decide)
    (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_local C 0 (by decide) (.int .i32) h)))
    S g rest
  exact this

end Silmaril.Wasm.Wax.Full.Decompile.Param
