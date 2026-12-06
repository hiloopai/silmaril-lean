module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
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
operators, comparisons, `select`, `block` and `if`, in any combination. Production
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
* a `tee` is never hoisted.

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

end Silmaril.Wasm.Wax.Full.Decompile.Param
