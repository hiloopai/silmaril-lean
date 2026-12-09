module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.TTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTTrees

@[expose] public section

/-! # The production decompiler on modules whose trees use `local.tee`

`decompile_ttreesModL` covers every list `fs` of (export name, `TFnL`) entries. Each function has:
* a single-result numeric signature;
* declared numeric locals;
* write statements `(k, e)`;
* a value tree, where any tree may contain `local.tee` at any depth.

Production `Convert.decompile` of `ttreesModL fs` returns `ttreesAstL fs`. In each function field,
that is the declarations, then each write statement's prefix and `x_k = w`, then the value's
statements, with every `tee` converted by `TTree.pw`. `ttreesModL_valid` gives `ModuleValid`.

The hypotheses are decidable data conditions:
* fewer than `2 ^ 32` functions;
* distinct export names;
* `tlocalsBoundedL`;
* `ttypesOkL`: every write statement's local and every `tee`'s local exist with the tree's type,
  and every value has the result type.

The proof is the `TTree` reification through the write-tracking `reifiesW_*` combinators,
composed by `forest_seq`. The module plumbing is the shared `Bodies` layer, which `WTrees` also
uses.

**What is claimed.** These are structural facts about production validation, the typed fold
and conversion:
* production validation records each tree's writes in operand order (`TTree.ws`). A block or
  `if` body's writes are checked with `localsOk` and not recorded outward;
* a `tee` is never hoisted, because it is not `Convert.foldable`.

There is no semantic preservation and no text or byte round trip. Writes go only to locals that
are already initialized. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production decompiler on every module of `tee` trees**: `Convert.decompile` returns the
explicit AST `ttreesAstL fs`. -/
theorem decompile_ttreesModL (fs : List (String × TFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : tlocalsBoundedL fs) (htys : ttypesOkL fs = true) :
    Convert.decompile (ttreesModL fs) = .ok (ttreesAstL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TTreesP.decompile_ttrees fs hlen hnd hb htys

/-- **The module of `tee` trees is valid** under the same hypotheses. -/
theorem ttreesModL_valid (fs : List (String × TFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : tlocalsBoundedL fs) (htys : ttypesOkL fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (ttreesModL fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.TTreesP.validate_ttrees fs hlen hnd hb htys)

/-! ## Kernel-checked instances -/

/-- Three functions with nested `tee`:
* `a : (i32) → i32`, with locals `x_1, x_2 : i32`, is
  `x_1 = (tee x_2 = x_0) + 1; (tee x_0 = x_1) * x_2`;
* `b : (f32) → f32`, with local `x_1 : f32`, is `(tee x_1 = 4.0).sqrt()`. The literal under the
  `tee` is not hoisted;
* `c : (i32) → i32`, with local `x_1 : i32`, is `do i32 { tee x_1 = x_0 } + x_1`. The block body's
  write is checked by `localsOk` and not recorded for the block. -/
def teeFns : List (String × TFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32, .int .i32],
     [(1, .bin .i32 .add (.tee 2 (.local 0)) (.int .i32 1))],
     .bin .i32 .mul (.tee 0 (.local 1)) (.local 2)⟩),
   ("b", ⟨([.float .f32], .float .f32), [.float .f32], [],
     .funop .f32 .sqrt (.tee 1 (.flt .f32 0x40800000#32))⟩),
   ("c", ⟨([.int .i32], .int .i32), [.int .i32], [],
     .bin .i32 .add (.block (.int .i32) (.tee 1 (.local 0))) (.local 1)⟩)]

/-- **Kernel-checked witness: nested `tee`**, through production `Convert.decompile` and
`ModuleValid`. -/
theorem decompile_tees : Convert.decompile (ttreesModL teeFns) = .ok (ttreesAstL teeFns) ∧
    Silmaril.Wasm.Validation.ModuleValid (ttreesModL teeFns) :=
  ⟨decompile_ttreesModL teeFns (by decide) (by decide) (by decide) (by decide),
    ttreesModL_valid teeFns (by decide) (by decide) (by decide) (by decide)⟩

/-- `x_k` as a Wax expression. -/
def tx (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- The statements of the three functions, spelled out. -/
theorem teeFns_stmts :
    (teeFns.map fun p => p.2.toB.stmts) =
      [[setWax 1 (binBody .add (teeWax 2 (tx 0)) (litWax .i32 1)),
        binBody .mul (teeWax 0 (tx 1)) (tx 2)],
       [funopWax .sqrt (teeWax 1 (floatWax .f32 0x40800000#32))],
       [binBody .add (Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩
          (Convert.L [teeWax 1 (tx 0)]))) (tx 1)]] := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
