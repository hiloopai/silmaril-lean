module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCompile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPipeline

@[expose] public section

/-! # Decompile → render → parse → compile for the constant template (conditional on lowering)

`pipeline_constI32_of` states that the production `RoundTrip.pipeline` returns the original
module `constI32 b`, for every `b : BitVec 32`. It assumes three facts that are **explicit
hypotheses**, because their proofs belong to the lowering lane (#8417), or wait on its shared
definition of the lowered template:

* `hlow`: the production lowering of `constAst b` is `L (Literal.intSpelling b)`, for a lowered
  template `L` with the literal text as a parameter;
* `hres`: on success of the literal reader, `resolveToCore (L s)` is the Core module with that
  literal's bits;
* `htrans`: **successful** lowering transports to the reparsed module. If `constAst b` lowers to
  `w`, then the parsed `p` with `parseString (constText b) = .ok p` lowers to `w` too. Nothing is
  claimed about failures, whose messages can depend on source locations.

Everything else is proved: decompile, render and parse (`sourcePrefix_constI32`), and the literal's
bits (`Literal.intBits_intSpelling`).

`exists_lowered_resolveToCore` shows that `hres` is satisfiable. A provisional candidate template,
private to the proof module, satisfies it. That candidate agrees with the production lowering's
rendered WAT on representative literals. Its proof rewrites the template's single `instrs` call
with the literal reader's success equation, and evaluates the literal-independent stages of
`Resolve.module_` and `Bridge` by kernel evaluation. Once the lowering lane publishes the shared
template, `hres` is to be discharged for it in the same way. No second public template is defined
here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `RoundTrip.compileCore` is lowering followed by `resolveToCore`. -/
theorem compileCore_eq (p : Module Loc) :
    RoundTrip.compileCore p = Lower.lowerModule p >>= resolveToCore := rfl

/-- The resolve-and-project stage holds for some lowered template (a private candidate). -/
theorem exists_lowered_resolveToCore :
    ∃ L : String → Target.Text.Module, ∀ s v, Resolve.intBits 32 s = .ok v →
      resolveToCore (L s) = .ok (constI32 v.toUInt32.toBitVec) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.exists_lowered_resolveToCore

/-- A 32-bit vector survives the trip through its natural number and `UInt32`. -/
theorem toUInt32_toNat_toBitVec (b : BitVec 32) : b.toNat.toUInt32.toBitVec = b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.toUInt32_toNat_toBitVec b

/-- **The production pipeline returns the original module**, given the lowering-lane facts. -/
theorem pipeline_constI32_of (b : BitVec 32) (L : String → Target.Text.Module)
    (hlow : Lower.lowerModule (constAst b) = .ok (L (Literal.intSpelling b)))
    (hres : ∀ s v, Resolve.intBits 32 s = .ok v →
      resolveToCore (L s) = .ok (constI32 v.toUInt32.toBitVec))
    (htrans : ∀ p w, parseString (constText b) = .ok p →
      Lower.lowerModule (constAst b) = .ok w → Lower.lowerModule p = .ok w) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32_of b L hlow hres htrans

end Silmaril.Wasm.Wax.Full.Decompile.Param
