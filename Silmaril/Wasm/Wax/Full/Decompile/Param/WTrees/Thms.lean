module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWTrees

@[expose] public section

/-! # The production decompiler on modules whose bodies write locals before their value

`decompile_wtreesModL` covers every list `fs` of (export name, `WFnL`) entries. Each function
has:
* a single-result numeric signature;
* declared numeric locals;
* write statements `(k, e)`, each `local.set k` of an `ETree`;
* an `ETree` value.

Production `Convert.decompile` of `wtreesModL fs` returns `wtreesAstL fs`. In each function
field, that is the declarations, then each write's prefix statements and `x_k = w` in order, then
the value's statements. `wtreesModL_valid` gives `ModuleValid`.

The hypotheses are explicit, decidable data conditions:
* fewer than `2 ^ 32` functions;
* distinct export names;
* `wlocalsBoundedL`: fewer than `2 ^ 32` parameters and declared locals per function;
* `wtypesOkL`: every write's local exists by the partition `localTy?` and its tree has that
  local's type, and every value has its function's result type.

Nothing about production's output or success is assumed.

**What is claimed.** These are structural facts about production validation, the typed fold
and conversion:
* each write is a statement whose fold entry has arity 0, so no later instruction takes it, or
  anything before it, as an operand;
* the statements appear in source order.

There is no claim of semantic preservation and no text or byte round trip. Writes go only to
locals that are already initialized (every parameter and declared numeric local), for which
production's context update is the identity. Writes inside expressions (`local.tee`) are not
part of this profile's trees. They have their own module theorem in `TTrees`, over the same
shared `Bodies` layer. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production decompiler on every write-then-value module**: `Convert.decompile` returns
the explicit AST `wtreesAstL fs`. -/
theorem decompile_wtreesModL (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    Convert.decompile (wtreesModL fs) = .ok (wtreesAstL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP.decompile_wtrees fs hlen hnd hb htys

/-- **The write-then-value module is valid** under the same hypotheses. -/
theorem wtreesModL_valid (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (wtreesModL fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP.validate_wtrees fs hlen hnd hb htys)

/-! ## Kernel-checked instances -/

/-- Two functions with writes:
* `a : (i32) → i32` with one declared `i32` local. It writes `x_1 = x_0 + 1`, then
  `x_0 = x_1`, and returns `x_0 * x_1`. The second write reads the local the first wrote, and
  writes a parameter.
* `b : (f32) → f32` with one declared `f32` local. It writes `x_1 = sqrt(4.0)`, whose literal
  production hoists ahead of the write, and returns `x_1 + x_0`. -/
def writesFns : List (String × WFnL) :=
  [("a", ⟨([.int .i32], .int .i32), [.int .i32],
     [(1, .bin .i32 .add (.local 0) (.int .i32 1)), (0, .local 1)],
     .bin .i32 .mul (.local 0) (.local 1)⟩),
   ("b", ⟨([.float .f32], .float .f32), [.float .f32],
     [(1, .funop .f32 .sqrt (.flt .f32 0x40800000#32))],
     .fbin .f32 .add (.local 1) (.local 0)⟩)]

/-- **Kernel-checked witness: writes before the value**, through production `Convert.decompile`
and `ModuleValid`. -/
theorem decompile_writes : Convert.decompile (wtreesModL writesFns) = .ok (wtreesAstL writesFns) ∧
    Silmaril.Wasm.Validation.ModuleValid (wtreesModL writesFns) :=
  ⟨decompile_wtreesModL writesFns (by decide) (by decide) (by decide) (by decide),
    wtreesModL_valid writesFns (by decide) (by decide) (by decide) (by decide)⟩

/-- `x_k` as a Wax expression. -/
def wx (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- Function `a`'s field body, spelled out: `let x_1: i32; x_1 = x_0 + 1; x_0 = x_1; x_0 * x_1;`. -/
theorem writesFns_a_body :
    declsOf 1 [.int .i32] ++ (writesFns[0].2).stmts =
      [Convert.mk (.let_ [(some (Convert.ident (Convert.localName 1)), some .i32)] none),
       setWax 1 (binBody .add (wx 0) (litWax .i32 1)),
       setWax 0 (wx 1),
       binBody .mul (wx 0) (wx 1)] := by
  rfl

/-- Function `b`'s field body, spelled out: `let x_1: f32; 4.0; x_1 = _.sqrt(); x_1 + x_0;`. The
hoisted literal stays ahead of the write it feeds. -/
theorem writesFns_b_body :
    declsOf 1 [.float .f32] ++ (writesFns[1].2).stmts =
      [Convert.mk (.let_ [(some (Convert.ident (Convert.localName 1)), some .f32)] none),
       floatWax .f32 0x40800000#32,
       setWax 1 (funopWax .sqrt Convert.hole),
       fbinWax .add (wx 1) (wx 0)] := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
