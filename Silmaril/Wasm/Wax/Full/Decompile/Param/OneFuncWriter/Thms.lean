module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTargetValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteCompileWat.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncWriter

/-! # The production writer's bytes are in the Core grammar, custom `name` section included

These are statements about **`Binary.outputBytes`**, the Wasm writer that `Pipeline.compile` runs.
They are not about the certified encoder `Binaryen.Exe.encodeModule?`. The read-back is **exact at
the Core level**: the certified decoder returns exactly the Core module. No byte equality with
any other encoder is claimed. The writer's bytes contain a `name` custom section that
`encodeModule?` does not write.

**Writer success is proved, not assumed.** Nothing here takes `Bridge.encodeChecked … = .ok`
as a premise. `encodeChecked_oneFuncOut` *derives* that success from the two halves below, so
`Decode.decodeModule_encodeChecked` (#8049) becomes usable without assuming it.

For the one-function output `oneFuncOut body`, and expression bytes `bb` that the writer emits for
`body` (`Emits (expr body) bb`):

1. **Writer equation** (`outputBytes_oneFuncOut`): `Binary.outputBytes (oneFuncOut body)` is
   exactly `frameBytes bb`. It needs `body` to be hint-free and fixed by empty hint attachment,
   and the code section's size to fit a `u32`. The custom `name` section is computed from the
   metadata. No code-metadata or `target_features` section is written.
2. **Core grammar** (`frameBytes_encodes`): if `bb` is in the Core expression grammar at `code`,
   and `code` mentions no data index, then `frameBytes bb` is in `Binary.Core.Encodes` at
   `treeMod .i32 code`. The `name` section is accepted by the grammar's `Customs` slot after the
   code section. The other sections are proved through the certified encoder's soundness lemmas
   on the same bytes.
3. **Composition** (`writer_core`): writer success, the grammar, and exact Core read-back by
   `Decode.decodeModule` and `decode?`.

**The all-`i32` single-`if` model, on R's resolved output.** R (#9558) proves
`Resolve.module_ … (itLowered c a b) = .ok (itOutput c a b)` and
`toCoreModule (itPayload c a b) = .ok (iMod c a b, {})`. V (#9560) proves
`Pipeline.toOutput po m = .ok (itOutput c a b)` from lowering. Here:
* `itOutput_eq`: `itOutput c a b = oneFuncOut (itBcode c a b)`, by `rfl`;
* on the actual body, proved by induction on the trees:
  * `hasHints_itBcode`: the body is hint-free;
  * `attachHints_itBcode`: empty hint attachment leaves it unchanged;
  * `fits_itBcode`: it is within the writer's bounds;
* `emits_itBcode`: the writer emits exactly `itBodyBytes c a b` from any state. These are
  explicit bytes on the model (`wbytes32`), so **writer success is proved**, and
  `itBodyBytes_length` gives their length `wlen32 c + wlen32 a + wlen32 b + 5`;
* `itOutput_writer_of`: the writer's bytes for `itOutput c a b` are
  `frameBytes (itBodyBytes c a b)`. `encodeChecked` succeeds on them; this is derived. They
  `Encodes` and decode to exactly `iMod c a b`, and `decompileBytes` gives `iAst c a b`;
* `toOutput_writer_of`: the same after production `Pipeline.toOutput`, under the lowering premise;
* `toOutput_writer_ite`: the lowering premise discharged by I4's `lowerIT_of` (#9536) for any
  module equal to `iAst c a b` up to locations, under `iNoRot` and the fuel bound.

**The production compile entry point.** `Pipeline.compile {} src` (Wax bytes → Wasm binary):
* `compile_ite_of_parse`: for any source bytes `src` that `parseBytes` reads to a module equal to
  `iAst c a b` up to locations;
* `compile_iModText`: for the model's own source `(iModText c a b).toUTF8`. The parse is
  discharged by `parse_iModText`;
* `compile_roundTrip_ite`: from any Wasm bytes `bytes₀` that `Encodes` `iMod c a b`, the
  following hold:
  * `decompileBytes` gives `iAst c a b`;
  * `Render.render` gives a string `str`;
  * `Pipeline.compile {} str.toUTF8` gives `frameBytes (itBodyBytes c a b)`;
  * those bytes decode as `bytes₀` does (`decodeModule` agrees on both).

  This is Core-level agreement, not byte equality: `bytes₀` need not equal the output.

**The body grammar** (`itBodyBytes_grammar`): `itBodyBytes c a b` is in `Core.Expr` at
`iteTopCode .i32 c a b`, for every tree triple. The proof is an induction on the trees, for this
model only, over the Core grammar's constructors: `local.get`, `block` and `if … else …` with
block type `i32`, and instruction sequences. The `i32` operator opcodes come from the bridge's
merged `binOp_encodes`. This is not a general writer grammar.

**Hypotheses that remain.** None assumes grammar, writer, `encodeChecked` or parse success.
* `iNoRot c a b` and `iDepth c a b + 2 ≤ Lower.dispatchFuel`: I4's lowering bounds;
* the section-size bound. `(codeContent (itBodyBytes c a b)).length < 2 ^ 32` is the exact
  condition that the writer's `u32` code-section size fits. On the compile theorems it is stated
  on the model as `(itBodyBytes c a b).length + 7 < 2 ^ 32`, which is sufficient for it
  (`codeContent_length_lt`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Writer equation.** The production writer's bytes for `oneFuncOut body` are
`frameBytes bb`, where `bb` is what the expression writer emits for `body`. -/
theorem outputBytes_oneFuncOut {body : List Target.BInstr} {bb : List UInt8}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32) :
    Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.outputBytes_oneFuncOut he hh ha hlen

/-- **Core grammar, `name` section included.** The writer's frame around Core expression bytes
`bb` of `code` encodes `treeMod .i32 code`. -/
theorem frameBytes_encodes {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hlen : (codeContent bb).length < 2 ^ 32) :
    Silmaril.Wasm.Binary.Core.Encodes (frameBytes bb) (treeMod .i32 code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.frame_encodes hg hd hlen

/-- **Writer success, grammar and exact Core read-back**, composed. -/
theorem writer_core {body : List Target.BInstr} {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = []) :
    Binary.outputBytes (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes bb) (treeMod .i32 code) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes bb).toArray⟩ =
        .ok (treeMod .i32 code) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes bb).toArray⟩ = some (treeMod .i32 code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.writer_core he hh ha hlen hg hd

/-- **The checked encoder succeeds, derived rather than assumed.** Given the bridge projection of
the payload, `Bridge.encodeChecked` returns exactly the writer's bytes. -/
theorem encodeChecked_oneFuncOut {body : List Target.BInstr} {bb : List UInt8}
    {code : Silmaril.Wasm.Expr} {l : Bridge.Layout}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hp : Bridge.toCoreModule (oneFuncPayload body) = .ok (treeMod .i32 code, l)) :
    Bridge.encodeChecked (oneFuncOut body) = .ok ⟨(frameBytes bb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.encodeChecked_oneFuncOut he hh ha hlen hg hd hp

/-- The `if` model's Core code mentions no data index, for every tree triple. -/
theorem dataIdxs_ite (c a b : BTree) :
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs (iteTopCode .i32 c a b) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.dataIdxs_ite c a b

/-- R's resolved output (#9558) is the one-function output around `itBcode c a b`. -/
theorem itOutput_eq (c a b : BTree) : itOutput c a b = oneFuncOut (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_eq c a b

/-- R's resolved body is hint-free. -/
theorem hasHints_itBcode (c a b : BTree) : Binary.hasHints (itBcode c a b) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.hasHints_itBcode c a b

/-- Empty hint attachment leaves R's resolved body unchanged. -/
theorem attachHints_itBcode (c a b : BTree) :
    Target.attachHints [] (itBcode c a b) = .ok (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.attachHints_itBcode c a b

/-- R's resolved body is within the writer's bounds. -/
theorem fits_itBcode (c a b : BTree) : Binary.Decode.Fits.instrs (itBcode c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.fits_itBcode c a b

/-- **Writer success on the body.** The expression writer emits exactly `itBodyBytes c a b`, from
any state. -/
theorem emits_itBcode (c a b : BTree) :
    Binary.Decode.Emits (Binary.expr (itBcode c a b)) (itBodyBytes c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_itBcode c a b

/-- **The body's bytes are in the Core grammar**, for every tree triple. -/
theorem itBodyBytes_grammar (c a b : BTree) :
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all (itBodyBytes c a b)
      (iteTopCode .i32 c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itBodyBytes_grammar c a b

/-- **W on the production resolved output.** The code section's byte-size bound is the only
hypothesis; the writer's success and the body grammar are proved. The writer's bytes for
`itOutput c a b` are `frameBytes (itBodyBytes c a b)`, including the `name` custom section.
`encodeChecked` succeeds on them (derived). They encode and decode to exactly `iMod c a b`, and
decompile to `iAst c a b`. -/
theorem itOutput_writer_of {c a b : BTree}
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Bridge.encodeChecked (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Encodes (frameBytes (itBodyBytes c a b)) (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        some (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itOutput_writer_of hsz

/-- **Production `toOutput`, then the writer**, under the lowering premise and the byte-size
bound. -/
theorem toOutput_writer_of (po : Options) {m : Module Loc} {c a b : BTree}
    (hL : Lower.lowerModule m (Pipeline.moduleOptions po) = .ok (itLowered c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput po m = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.toOutput_writer_of po hL hsz

/-- **I4, `toOutput`, then the writer.** Any module equal to `iAst c a b` up to locations goes
through production `Pipeline.toOutput {}` to `itOutput c a b`, under `iNoRot` and the fuel bound
of I4 (#9536, `lowerIT_of`). The writer then gives `frameBytes (itBodyBytes c a b)`, which
decodes to exactly `iMod c a b` and decompiles to `iAst c a b`. Besides I4's bounds, only the
byte-size bound remains as a hypothesis. -/
theorem toOutput_writer_ite {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) {p : Module Loc} (hp : SameUpToLoc p (iAst c a b))
    (hsz : (codeContent (itBodyBytes c a b)).length < 2 ^ 32) :
    Pipeline.toOutput {} p = .ok (itOutput c a b) ∧
      Binary.outputBytes (itOutput c a b) = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.toOutput_writer_ite hr hd hp hsz

/-- The length of the body's expression bytes, on the model. -/
theorem itBodyBytes_length (c a b : BTree) :
    (itBodyBytes c a b).length = wlen32 c + wlen32 a + wlen32 b + 5 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.itBodyBytes_length c a b

/-- The code section fits a `u32` when the body's bytes plus seven do. -/
theorem codeContent_length_lt {bb : List UInt8} (h : bb.length + 7 < 2 ^ 32) :
    (codeContent bb).length < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.codeContent_length_lt h

/-- **The compile seam.** With default options, on source bytes that parse to a module with no open
conditions, production `Pipeline.compile` is `toOutput` followed by the writer. -/
theorem compile_of_parse {src : ByteArray} {p : Module Loc} (hp : parseBytes src = .ok p)
    (hc : Pipeline.openConds p = []) :
    Pipeline.compile {} src =
      (Pipeline.toOutput {} p >>= fun out => (Binary.outputBytes out).mapError .encode) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.compile_of_parse hp hc

/-- **Production `Pipeline.compile`**, from any source bytes that parse to the model up to
locations. -/
theorem compile_ite_of_parse {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel) {src : ByteArray} {p : Module Loc}
    (hp : parseBytes src = .ok p) (hs : SameUpToLoc p (iAst c a b))
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} src = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.compile_ite_of_parse hr hd hp hs hsz

/-- **Production `Pipeline.compile` on the model's own source**, with the parse discharged
(`parse_iModText`). -/
theorem compile_iModText {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32) :
    Pipeline.compile {} (iModText c a b).toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        .ok (iMod c a b) ∧
      Convert.decompileBytes ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.compile_iModText hr hd hsz

/-- **Wasm bytes → Wax source → Wasm bytes, through production.** Any bytes in the grammar of
`iMod c a b` decompile and render to a source, whose production compilation decodes exactly as
the input does. This is Core-level agreement, not byte equality. -/
theorem compile_roundTrip_ite {c a b : BTree} (hr : iNoRot c a b = true)
    (hd : iDepth c a b + 2 ≤ Lower.dispatchFuel)
    (hsz : (itBodyBytes c a b).length + 7 < 2 ^ 32)
    {bytes₀ : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes₀.data.toList (iMod c a b)) :
    ∃ str, Convert.decompileBytes bytes₀ = .ok (iAst c a b) ∧ Render.render (iAst c a b) = .ok str ∧
      Pipeline.compile {} str.toUTF8 = .ok ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameBytes (itBodyBytes c a b)).toArray⟩ =
        Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes₀ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.compile_roundTrip_ite hr hd hsz he

/-! ## Writer and Core-grammar helpers for `i32` structured bodies

These are the instruction-level facts used above, stated for any bodies. They are reusable by
models with nested `block`/`if`. They cover only `local.get`, the `i32` binary operators, and
`block` and `if … else …` with block type `i32`; they are not the bridge's general writer
grammar. -/

theorem emits_instrs_nil : Binary.Decode.Emits (Binary.instrs []) [] := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_instrs_nil

theorem emits_instrs_cons {i : Target.BInstr} {l : List Target.BInstr} {b₁ b₂ : List UInt8}
    (h₁ : Binary.Decode.Emits (Binary.instr i) b₁) (h₂ : Binary.Decode.Emits (Binary.instrs l) b₂) :
    Binary.Decode.Emits (Binary.instrs (i :: l)) (b₁ ++ b₂) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_instrs_cons h₁ h₂

/-- `instrs` of a concatenation emits the two halves' bytes in turn. -/
theorem emits_instrs_append {l₁ l₂ : List Target.BInstr} {b₁ b₂ : List UInt8}
    (h₁ : Binary.Decode.Emits (Binary.instrs l₁) b₁) (h₂ : Binary.Decode.Emits (Binary.instrs l₂) b₂) :
    Binary.Decode.Emits (Binary.instrs (l₁ ++ l₂)) (b₁ ++ b₂) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_instrs_append h₁ h₂

theorem emits_expr {l : List Target.BInstr} {b : List UInt8}
    (h : Binary.Decode.Emits (Binary.instrs l) b) :
    Binary.Decode.Emits (Binary.expr l) (b ++ [0x0B]) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_expr h

/-- What a writer emits is determined. -/
theorem emits_det {e : Binary.Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Binary.Decode.Emits e b₁)
    (h₂ : Binary.Decode.Emits e b₂) : b₁ = b₂ := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_det h₁ h₂

theorem emits_localGet_lt {k : Nat} (hk : k < 128) :
    Binary.Decode.Emits (Binary.instr (.localGet k)) [0x20, k.toUInt8] := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_localGet_lt hk

theorem emits_binOp (o : Silmaril.Wasm.IntBinOp) :
    Binary.Decode.Emits (Binary.instr (.binOp (tnum .i32 o)))
      [(Binary.binOpCode (tnum .i32 o)).toUInt8] := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_binOp o

theorem emits_block {body : List Target.BInstr} {bb : List UInt8}
    (h : Binary.Decode.Emits (Binary.instrs body) bb) :
    Binary.Decode.Emits (Binary.instr (.block () (some (.valType .i32)) body))
      ([0x02, 0x7F] ++ bb ++ [0x0B]) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_block h

/-- An `if` with a non-empty else branch writes `else`. -/
theorem emits_if {t e : List Target.BInstr} {bt be : List UInt8}
    (ht : Binary.Decode.Emits (Binary.instrs t) bt) (he : Binary.Decode.Emits (Binary.instrs e) be)
    (hne : e.isEmpty = false) :
    Binary.Decode.Emits (Binary.instr (.if () (some (.valType .i32)) t e))
      ([0x04, 0x7F] ++ bt ++ [0x05] ++ be ++ [0x0B]) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.emits_if ht he hne

theorem hasHints_append (l₁ l₂ : List Target.BInstr) :
    Binary.hasHints (l₁ ++ l₂) = (Binary.hasHints l₁ || Binary.hasHints l₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.hasHints_append l₁ l₂

theorem attachList_append (hs : List (Nat × Target.Hints Nat)) (l₁ l₂ : List Target.BInstr)
    (n : Nat) : (Target.attachList hs (l₁ ++ l₂) n).1 =
      (Target.attachList hs l₁ n).1 ++
        (Target.attachList hs l₂ (Target.attachList hs l₁ n).2).1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.attachList_append hs l₁ l₂ n

theorem fits_append {l₁ l₂ : List Target.BInstr} (h₁ : Binary.Decode.Fits.instrs l₁)
    (h₂ : Binary.Decode.Fits.instrs l₂) : Binary.Decode.Fits.instrs (l₁ ++ l₂) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.fits_append h₁ h₂

theorem instrs_append {F : Silmaril.Wasm.Binary.Core.Forms} {b₁ b₂ : List UInt8}
    {is₁ is₂ : List Silmaril.Wasm.Instr} (h₁ : Silmaril.Wasm.Binary.Core.Instrs F b₁ is₁)
    (h₂ : Silmaril.Wasm.Binary.Core.Instrs F b₂ is₂) :
    Silmaril.Wasm.Binary.Core.Instrs F (b₁ ++ b₂) (is₁ ++ is₂) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.instrs_append h₁ h₂

theorem localGet_gram_lt {F : Silmaril.Wasm.Binary.Core.Forms} {k : Nat} (hk : k < 128) :
    Silmaril.Wasm.Binary.Core.Instr F [0x20, k.toUInt8] (.localGet ⟨Convert.idx k⟩) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.localGet_gram_lt hk

/-- The `i32` operator opcodes, through the bridge's merged `binOp_encodes`. -/
theorem binOp_gram_all {F : Silmaril.Wasm.Binary.Core.Forms} (o : Silmaril.Wasm.IntBinOp) :
    Silmaril.Wasm.Binary.Core.Instr F [(Binary.binOpCode (tnum .i32 o)).toUInt8]
      (.intBinOp .i32 o) := Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.binOp_gram_all o

/-! ## With one memory: memory32 profile

`oneFuncMemOut n mx body` adds one `i32`-addressed, unshared, default-page-size memory with
`u32` limits. The writer's bytes are `frameMemBytes n mx bb`, with the memory section between
the function and export sections. They are in the Core grammar at `memMod n mx code`, and the
certified decoder returns exactly that module.

**Encoding grammar and Core read-back only.** Static validity of the module is not claimed: for
example, the limits' `min ≤ max` and range constraints, that memory indices are in bounds, and
the typing of addresses and operands. Run-time address bounds are a dynamic matter and are not
part of static validity either. Decompilation is not claimed. memory64, shared memory, custom
page sizes and multiple memories are outside this profile. -/

/-- **Writer equation with one memory.** -/
theorem outputBytes_oneFuncMemOut (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32)))
    {body : List Target.BInstr} {bb : List UInt8}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32) :
    Binary.outputBytes (oneFuncMemOut n mx body) = .ok ⟨(frameMemBytes n mx bb).toArray⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.outputBytes_oneFuncMemOut n mx he hh ha hlen

/-- **The memory frame in the Core grammar**, `name` section included. -/
theorem frameMemBytes_encodes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) {bb : List UInt8}
    {code : Silmaril.Wasm.Expr}
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hlen : (codeContent bb).length < 2 ^ 32) :
    Silmaril.Wasm.Binary.Core.Encodes (frameMemBytes n mx bb) (memMod n mx code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.frameMem_encodes n mx hg hd hlen

/-- **Exact Core read-back of the memory frame.** -/
theorem decodeModule_frameMemBytes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32)))
    {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = [])
    (hlen : (codeContent bb).length < 2 ^ 32) :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨(frameMemBytes n mx bb).toArray⟩ =
      .ok (memMod n mx code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.decode_frameMem n mx hg hd hlen

/-- **Production writer, then the certified decoder.** The writer's result for `oneFuncMemOut`,
fed to `Decode.decodeModule`, is exactly `memMod n mx code`. -/
theorem decodeModule_outputBytes_oneFuncMemOut (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32)))
    {body : List Target.BInstr} {bb : List UInt8} {code : Silmaril.Wasm.Expr}
    (he : Binary.Decode.Emits (Binary.expr body) bb) (hh : Binary.hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hlen : (codeContent bb).length < 2 ^ 32)
    (hg : Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb code)
    (hd : Silmaril.Wasm.Binary.Core.Expr.dataIdxs code = []) :
    (Binary.outputBytes (oneFuncMemOut n mx body) >>= fun b =>
        (Silmaril.Wasm.Binary.Core.Decode.decodeModule b).mapError toString) =
      .ok (memMod n mx code) := by
  simp [outputBytes_oneFuncMemOut n mx he hh ha hlen, decodeModule_frameMemBytes n mx hg hd hlen,
    bind, Except.bind, Except.mapError]

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
