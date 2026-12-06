module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCompile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPipeline

@[expose] public section

/-! # Decompile → render → parse → compile for the constant template

**Proved here**, for every `b : BitVec 32` and every literal text `s`:

* `resolveToCore_constLowered`: if the literal reader succeeds, `Resolve.intBits 32 s = .ok v`,
  then `resolveToCore (constLowered s)` is the Core module with those bits. The proof:
  1. proves a singleton lemma, the template's single `instrs` call under the success equation;
  2. normalizes the literal-independent stages (`SugarExpand.expandChecked`, `Resolve.prepared`)
     separately;
  3. rewrites the body loop over the concrete field list with that lemma;
  4. closes the literal-free remainder of `Resolve` and `Bridge` by kernel evaluation.

  Malformed literals are not characterized.
* `toUInt32_toNat_toBitVec`, and the compositions below.

**Two lowering premises remain explicit hypotheses** (the lowering lane, #8417):

* `hlow`: `Lower.lowerModule (constAst b) = .ok (constLowered (Literal.intSpelling b))`;
* `htrans`: **successful** lowering transports to the reparsed module. If `constAst b` lowers to
  `w`, then the parsed `p` (`parseString (constText b) = .ok p`) lowers to `w`. Failures are not
  compared, because their messages carry source spans.

`pipeline_constI32` concludes `RoundTrip.pipeline (constI32 b) = .ok (constI32 b)` from these two.
`pipeline_constI32_of_sameUpToLoc` concludes the same from the lowering lane's single premise:
every module equal to `constAst b` up to locations lowers to `constLowered (intSpelling b)`.
`pipeline_constI32_of` is the generic composition over any lowered template `L`, with its
resolve fact as a third hypothesis.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `RoundTrip.compileCore` is lowering followed by `resolveToCore`. -/
theorem compileCore_eq (p : Module Loc) :
    RoundTrip.compileCore p = Lower.lowerModule p >>= resolveToCore := rfl

/-- **The resolve-and-project stage on the lowered template**, on success of the literal reader. -/
theorem resolveToCore_constLowered (s : String) (v : Nat) (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (constLowered s) = .ok (constI32 v.toUInt32.toBitVec) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.resolveToCore_constLowered s v h

/-- A 32-bit vector survives the trip through its natural number and `UInt32`. -/
theorem toUInt32_toNat_toBitVec (b : BitVec 32) : b.toNat.toUInt32.toBitVec = b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.toUInt32_toNat_toBitVec b

/-- The generic composition: any lowered template `L` with the lowering, resolve and transport
facts. -/
theorem pipeline_constI32_of (b : BitVec 32) (L : String → Target.Text.Module)
    (hlow : Lower.lowerModule (constAst b) = .ok (L (Literal.intSpelling b)))
    (hres : ∀ s v, Resolve.intBits 32 s = .ok v →
      resolveToCore (L s) = .ok (constI32 v.toUInt32.toBitVec))
    (htrans : ∀ p w, parseString (constText b) = .ok p →
      Lower.lowerModule (constAst b) = .ok w → Lower.lowerModule p = .ok w) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32_of b L hlow hres htrans

/-- **The production pipeline returns the original module**, from the two lowering premises. -/
theorem pipeline_constI32 (b : BitVec 32)
    (hlow : Lower.lowerModule (constAst b) = .ok (constLowered (Literal.intSpelling b)))
    (htrans : ∀ p w, parseString (constText b) = .ok p →
      Lower.lowerModule (constAst b) = .ok w → Lower.lowerModule p = .ok w) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32 b hlow htrans

/-- The same from the lowering lane's single, success-only premise on the profile. -/
theorem pipeline_constI32_of_sameUpToLoc (b : BitVec 32)
    (h : ∀ p, SameUpToLoc p (constAst b) →
      Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b))) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32_of_sameUpToLoc b h

end Silmaril.Wasm.Wax.Full.Decompile.Param
